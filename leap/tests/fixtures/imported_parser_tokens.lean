module
public import Lean
public meta section
open Lean Parser
partial def skipFn (n : Nat) : ParserFn := fun c s => if n > 0 then skipFn (n - 1) c s else termParser.fn c s
def skipping (p : Parser) : Parser := { p with fn := skipFn 2 }
@[combinator_formatter skipping] def skipping.formatter (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p
@[combinator_parenthesizer skipping] def skipping.parenthesizer (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p
namespace Hidden
@[scoped term_parser] def boxed := leading_parser (withAnonymousAntiquot := false) "⊠⊠" >> skipping termParser
end Hidden
end
