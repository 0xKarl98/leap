partial def answer (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  unless line.isEmpty do
    output.putStrLn s!"echo: {line.trimAscii}"
    output.flush
    answer input output

def main : IO UInt32 := do
  IO.eprintln "ready"
  answer (← IO.getStdin) (← IO.getStdout)
  let _ ← IO.Process.spawn { cmd := "sleep", args := #["100"], stdin := .null, stdout := .null, stderr := .null }
  IO.println "bye"
  return 3
