import LinksS5
namespace S5Project
open S5Procure S4Front S4Tree

-- Step 8 of the engineering packet. A common origin is renamed.
-- The two catalogues agree on the primitive constraints and prices.
def renamed : Envelope := { disputed_source with graphs := disputed_source.graphs.take 1 }
def actualLineage : Envelope := { disputed_source with graphs := disputed_source.graphs.drop 1 }

theorem blindspot :
    renamed.policy = .holds ∧ actualLineage.policy = .mixed ∧
    disputed_source.policy = .mixed ∧ renamed.active bd = false ∧
    actualLineage.active bd = true ∧ disputed_source.active bd = true ∧
    disputed_source.active abd = false := by decide

theorem oldGraph : Core (renamed.b.live renamed.items) :=
  renamed.retainCore (by decide) (by decide) (by decide) (by decide)
theorem eitherGraph : Core (disputed_source.b.live disputed_source.items) :=
  disputed_source.retainCore (by decide) (by decide) (by decide) (by decide)

theorem lostSaving :
    wins read actual (fun _ => 1) menu (renamed.b.live renamed.items) 2 ∧
    ¬ wins read actual (fun _ => 1) menu (disputed_source.b.live disputed_source.items) 2 ∧
    wins read actual (fun _ => 1) menu (disputed_source.b.live disputed_source.items) 3 := by
  refine ⟨(renamed.two oldGraph).mpr blindspot.1,?_,?_⟩
  · rw [disputed_source.two eitherGraph,blindspot.2.2.1]
    decide
  · exact (tariff _ _ eitherGraph _ 3).mpr (.inl (by decide))

-- Each graph in the correlated pair works, and one shared checklist
-- suffices. A single graph made of all edge possibilities over-refuses.
theorem overRefusal :
    whole_graphs.policy = .holds ∧ overapproximation.policy = .mixed ∧
    whole_graphs.price = some 4 ∧ overapproximation.price = none ∧
    whole_graphs.b.live whole_graphs.items = [bc,bcd,ab,abc] ∧
    overapproximation.b.live overapproximation.items = domain := by decide

theorem shared :
    ∃ t, Pool52.total Item.price t = 4 ∧
    (∀ g ∈ whole_graphs.graphs, ∀ w ∈ g.book.live t,
         shortcut w = S3Port.run S4Four.port (valid w)) ∧
    ∀ z, z ⊆ whole_graphs.items →
      (∀ g ∈ whole_graphs.graphs, ∀ w ∈ g.book.live z, shortcut w = actual w) →
       4 ≤ Pool52.total Item.price z := by
  have v := overRefusal.2.2.1
  unfold Envelope.price at v
  cases h : whole_graphs.plan with
  | none => simp [h] at v
  | some t =>
    simp only [h,Option.map_some,Option.some.injEq] at v
    obtain ⟨p,q⟩ := whole_graphs.minimum h
    exact ⟨t,v,p,fun z i f => v ▸ (q z i f)⟩

end S5Project
