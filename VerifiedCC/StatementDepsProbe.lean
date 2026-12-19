def probeSem (n : Nat) : Prop := n ≥ 0
def probeStmt : Prop := ∀ n, probeSem n
