def probeCompile (n : Nat) : Nat := n + 1
def probeStmt (k : Nat) : Prop := probeCompile k = k + 1
def probeTop : Prop := ¬ probeStmt 0
