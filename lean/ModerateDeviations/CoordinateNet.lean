import ModerateDeviations.Denominator

/-! Rectangle events under a finite coordinate map, as used in Appendix D. -/

namespace ModerateDeviations

open RectangleCLT Set

/-- Expand a net vector by assigning the same value to all coordinates with
one representative. -/
def expandNetVector {m d : ℕ} (representative : Fin d → Fin m) (z : Vector m) : Vector d :=
  fun j => z (representative j)

/-- Merge the interval constraints of all coordinates with the same
representative. The merged interval may be empty. -/
def netPreimageRect {m d : ℕ} (representative : Fin d → Fin m) (R : Rect d) : Rect m where
  interval := fun s => ⋂ j, if representative j = s then R.interval j else univ
  ordConnected := fun s => ordConnected_iInter fun j => by
    by_cases h : representative j = s
    · simpa only [if_pos h] using R.ordConnected j
    · simp only [if_neg h]
      infer_instance
  measurable := fun s => MeasurableSet.iInter fun j => by
    by_cases h : representative j = s
    · simpa only [if_pos h] using R.measurable j
    · simp only [if_neg h]
      exact MeasurableSet.univ

/-- The rectangle on the net is the exact preimage of the ambient rectangle
under coordinate expansion. -/
theorem mem_netPreimageRect_iff {m d : ℕ} (representative : Fin d → Fin m)
    (R : Rect d) (z : Vector m) :
    z ∈ (netPreimageRect representative R).carrier ↔ expandNetVector representative z ∈ R.carrier := by
  simp only [Rect.carrier, mem_pi, mem_univ, true_implies]
  change (∀ s, z s ∈ ⋂ j, if representative j = s then R.interval j else univ) ↔
    ∀ j, z (representative j) ∈ R.interval j
  simp only [mem_iInter]
  constructor
  · intro h j
    simpa only [if_pos rfl] using h (representative j) j
  · intro h s j
    by_cases hRep : representative j = s
    · simpa only [if_pos hRep, hRep] using h j
    · simp only [if_neg hRep, mem_univ]

/-- A uniform error from the expanded net vector gives both shifted-net
rectangle inclusions, with the shift applied before merging the constraints. -/
theorem net_rectangle_sandwich {m d : ℕ} (representative : Fin d → Fin m)
    (R : ClosedRectangle d) {z : Vector m} {x : Vector d} {η : ℝ}
    (hApprox : ∀ j, |x j - z (representative j)| ≤ η) :
    (z ∈ (netPreimageRect representative (R.shiftedRect (-η))).carrier → x ∈ R.carrier) ∧
    (x ∈ R.carrier → z ∈ (netPreimageRect representative (R.shiftedRect η)).carrier) := by
  constructor
  · intro hIn
    exact R.mem_of_mem_contracted hApprox ((mem_netPreimageRect_iff _ _ _).mp hIn)
  · intro hIn
    exact (mem_netPreimageRect_iff _ _ _).mpr (R.mem_expanded_of_mem hApprox hIn)

end ModerateDeviations
