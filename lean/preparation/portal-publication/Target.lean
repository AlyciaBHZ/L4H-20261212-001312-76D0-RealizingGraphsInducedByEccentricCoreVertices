import Mathlib

def wishpool_target_prop : Prop :=
  let pairCount (W : Type) (H : SimpleGraph W) (v u : W) : ℕ :=
    Nat.card {S : H.Subgraph // S.Connected ∧ v ∈ S.verts ∧ u ∈ S.verts}
  let eccentricNumber (W : Type) (H : SimpleGraph W) (v : W) : ℕ :=
    sInf (Set.range (pairCount W H v))
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    ∃ (W : Type) (H : SimpleGraph W),
      Finite W ∧ H.Connected ∧
        Nonempty
          (SimpleGraph.Iso G
            (H.induce {v : W | ∀ w : W, eccentricNumber W H w ≤ eccentricNumber W H v}))
