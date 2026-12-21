import Obligation637
import Separate47

/- Checked twice, using the R47 public compilation plan, and using
   the S4/S7 import closure. Their modules must not shadow one another. -/
namespace Joint637
variable {W H V I B : Type} (D : W → Prop) (ans : W → H → Prop)
  (view : W → V) (ask : W → I → B)

def distinction : Need (W × W) I :=
  ⟨fun p => Origin47.conflict D ans view p.1 p.2,
    fun p i => ask p.1 i ≠ ask p.2 i⟩

theorem historical (s : Pick I) :
    Separate47.exactAt D ans view ask s ↔ (distinction D ans view ask).covers s := by
  rw [Separate47.separation]
  exact ⟨fun h p => h p.1 p.2,fun h x y => h (x,y)⟩

end Joint637
