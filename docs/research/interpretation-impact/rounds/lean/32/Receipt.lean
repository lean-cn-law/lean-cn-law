namespace Receipt32
open Apply32 Inputs32 CnLaw.Interpretation
theorem firstLink :
    ConclusionAt ((linked.take 1).map (entry false)) 20250101 () False ∧
    ¬ ConclusionAt ((linked.take 1).map (entry true)) 20250101 () False := by
  constructor
  · refine ⟨⟨entry false 585,List.mem_cons_self,⟨rfl,rfl,Or.inl rfl⟩⟩,?_⟩
    intro c k _
    have e : c = entry false 585 := List.mem_singleton.mp k
    rw [e]
    exact iff_of_false (show ¬(585=114) by decide) id
  · rintro ⟨⟨c,m,p⟩,_⟩
    have e : c = entry true 585 := List.mem_singleton.mp m
    rw [e] at p
    have h : true = false ∨ 585 ∈ applied := p.2.2
    exact (by decide : ¬(true = false ∨ 585 ∈ applied)) h

-- A result can be unanimous while different worlds rely on different candidates.
variable {W C : Type}
def existsReply (xs : List (Candidate C)) (day : Nat) (facts : C) (a : Prop) :=
  ∃ x ∈ xs, x.eligibleAt day facts ∧ (x.holds facts ↔ a)
theorem transferConsensus (xs : List (Candidate C)) (day : Nat) (facts : C) (P : W → Prop)
    (legal : W → Prop) (q : Prop)
    (complete : ∀ w, P w → existsReply xs day facts (legal w))
    (sound : ∀ c ∈ xs, c.eligibleAt day facts → ∃ w, P w ∧ (c.holds facts ↔ legal w)) :
    ConclusionAt xs day facts q ↔
      Source32.must P (fun w a => legal w ↔ a) q := by
  constructor
  · rintro ⟨⟨c,m,e⟩,h⟩
    obtain ⟨w,t,_⟩ := sound c m e
    refine ⟨⟨w,t⟩,fun v p => ?_⟩
    obtain ⟨z,k,l,u⟩ := complete v p
    exact u.symm.trans (h z k l)
  · rintro ⟨⟨w,p⟩,h⟩
    obtain ⟨x,m,e,_⟩ := complete w p
    refine ⟨⟨x,m,e⟩,fun z k l => ?_⟩
    obtain ⟨v,u,d⟩ := sound z k l
    exact d.trans (h v u)
end Receipt32

#print axioms Receipt32.firstLink
#print axioms Receipt32.transferConsensus
