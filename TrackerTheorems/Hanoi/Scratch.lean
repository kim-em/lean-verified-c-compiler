import TrackerTheorems.Hanoi.Body
open TrackerTheorems.Hanoi LeanCFrontend.Ast
#eval repr ((program.functions.toList.find? (·.symbol == "main")).get!.body.get!.body)
#eval repr ((program.functions.toList.find? (·.symbol == "print_ull")).get!.body.get!)
#eval repr (program.globals.toList.map (fun g => (g.name, g.symbol)))
#eval repr (program.functions.toList.map (fun g => (g.symbol)))
