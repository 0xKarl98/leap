module

public import Interface.Stored

/-! Another entry in `Interface.Stored` gives this definition another value. -/

public section

namespace Interface

@[expose] def hasKey : Nat := stored_key 5

example : hasKey = 1 := rfl

end Interface
