def probeCompile (n : Nat) : Nat := n + 1
def probeSem (n : Nat) : Prop := n > 0
def probeK : ByteArray := b"ac"
theorem probeThm : probeK = probeK := rfl
