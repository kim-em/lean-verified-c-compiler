def probeCompile (n : Nat) : Nat := n + 1
def probeSem2 (n : Nat) : Prop := n > 0
def probeStmt (P : Nat → Prop) : Prop := ∀ n, P (probeCompile n)
def probeMid (P : Nat → Prop) : Prop := probeStmt P
def probeTop : Prop := probeMid (fun _ => ¬ probeStmt (fun n => n = 1))
