//! Single source of truth for the commands a leap release ships (`release/commands.txt`).
//! Shared by `leap-elab` (`main.rs`, `cli::lake_sysroot`) and `leap-launch` so release builds,
//! `install.sh`, the version-free front, and Lake workspace sysroots never drift.
#![forbid(unsafe_code)]

use std::ffi::OsStr;
use std::path::Path;

const COMMANDS_TXT: &str = include_str!("../../release/commands.txt");

/// Every command listed in `release/commands.txt`, in file order.
pub(crate) fn shipped() -> impl Iterator<Item = &'static str> {
    COMMANDS_TXT
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
}

/// Match `arg0`'s file name against `release/commands.txt`.
pub(crate) fn lookup_shipped(arg0: &OsStr) -> Option<&'static str> {
    let name = Path::new(arg0).file_name()?.to_str()?;
    shipped().find(|&cmd| cmd == name)
}

/// Commands linked into a Lake workspace sysroot (`.lake/leap/bin/`): every shipped command other than `leap`.
#[allow(dead_code)]
pub(crate) fn lake_sysroot() -> impl Iterator<Item = &'static str> {
    shipped().filter(|&cmd| cmd != "leap")
}

/// Exhaustive enum of shipped `argv[0]` commands dispatched by `leap-elab`.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ShippedCommand {
    Leap,
    Lean,
    Lake,
    Leanchecker,
}

#[allow(dead_code)]
impl ShippedCommand {
    pub(crate) const ALL: &'static [(&'static str, Self)] = &[
        ("leap", Self::Leap),
        ("lean", Self::Lean),
        ("lake", Self::Lake),
        ("leanchecker", Self::Leanchecker),
    ];

    pub(crate) fn from_name(name: &str) -> Option<Self> {
        Self::ALL.iter().find_map(|&(n, cmd)| (n == name).then_some(cmd))
    }

    pub(crate) fn from_arg0(arg0: &OsStr) -> Option<Self> {
        Self::from_name(lookup_shipped(arg0)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commands_txt_matches_shipped_enum_and_release_scripts() {
        let listed: Vec<&str> = shipped().collect();
        assert!(!listed.is_empty(), "release/commands.txt must list shipped commands");
        assert!(listed.contains(&"leap"), "release/commands.txt must include `leap`");
        let mut unique = listed.clone();
        unique.sort_unstable();
        unique.dedup();
        assert_eq!(unique.len(), listed.len(), "release/commands.txt contains duplicate commands: {listed:?}");
        for &cmd in &listed {
            assert!(
                cmd.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-'),
                "invalid command name in release/commands.txt: {cmd:?}"
            );
        }

        let dispatched: Vec<&str> = ShippedCommand::ALL.iter().map(|&(n, _)| n).collect();
        assert_eq!(
            listed, dispatched,
            "release/commands.txt and ShippedCommand::ALL must match exactly"
        );
        for &cmd in &listed {
            assert_eq!(lookup_shipped(OsStr::new(cmd)), Some(cmd));
            assert!(ShippedCommand::from_arg0(OsStr::new(cmd)).is_some());
        }

        // Verify release/build.sh and install.sh both consume commands.txt rather than diverging lists.
        let build_sh = include_str!("../../release/build.sh");
        assert!(
            build_sh.contains("release/commands.txt"),
            "release/build.sh must read release/commands.txt"
        );
        assert!(
            build_sh.contains("$root/commands.txt"),
            "release/build.sh must bundle commands.txt into the release root"
        );
        let install_sh = include_str!("../../install.sh");
        assert!(
            install_sh.contains("$staged/commands.txt"),
            "install.sh must read $staged/commands.txt"
        );
        let test_front = include_str!("../../release/test-front.sh");
        assert!(
            test_front.contains("commands.txt"),
            "release/test-front.sh must test every command in release/commands.txt"
        );
    }
}
