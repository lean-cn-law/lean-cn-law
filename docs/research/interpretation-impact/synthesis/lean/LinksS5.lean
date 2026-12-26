import AlternativesS5
namespace S5Project
def disputed_source : Envelope := ⟨[⟨"L",true,1⟩,⟨"R",false,1⟩,⟨"copyL",true,0⟩,⟨"R2",false,2⟩,⟨"L3",true,2⟩],
  [⟨"control-9a218c5a3683",[("L",["a"]),("R",["d"]),("copyL",["a"]),("R2",["e"]),("L3",["b","f"])]⟩,⟨"control-7f4c43a8c493",[("L",["a"]),("R",["d"]),("copyL",["a"]),("R2",["e"]),("L3",["a","b"])]⟩]⟩
def overapproximation : Envelope := ⟨[⟨"L1",true,1⟩,⟨"L2",true,1⟩,⟨"R1",false,1⟩,⟨"R2",false,1⟩],
  [⟨"ab.ab.ac.ac",[("L1",["a","b"]),("L2",["a","b"]),("R1",["a","c"]),("R2",["a","c"])]⟩]⟩
def whole_graphs : Envelope := ⟨[⟨"L1",true,1⟩,⟨"L2",true,1⟩,⟨"R1",false,1⟩,⟨"R2",false,1⟩],
  [⟨"a.b.a.c",[("L1",["a"]),("L2",["b"]),("R1",["a"]),("R2",["c"])]⟩,⟨"b.a.c.a",[("L1",["b"]),("L2",["a"]),("R1",["c"]),("R2",["a"])]⟩]⟩
end S5Project
