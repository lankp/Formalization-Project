/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.SkyscraperHom

/-!
# Example: the skyscraper sheaf of the point of the spectrum of a field

The hypotheses of [Lan26l, Lemma 3.1] (`lem:skyscraper`) are satisfiable: the scheme
$\operatorname{Spec}(k)$ over a field $k$ is of finite type over $k$ and its point is closed.
-/

open CategoryTheory AlgebraicGeometry FourierMukai.CompleteIntersection

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- [Lan26l, Lemma 3.1] for $X = \operatorname{Spec}(k)$ and its point. -/
example (k : Type u) [Field k] (x : Spec (.of k)) (n : ℕ) :
    letI := modulesLinearOverField k (𝟙 (Spec (.of k)))
    letI := Scheme.residueFieldAlgebraOfStalkStructureMap k (𝟙 (Spec (.of k))) x
    Module.finrank k
        (skyscraperObj (Spec (.of k)) x ⟶ (skyscraperObj (Spec (.of k)) x)⟦(n : ℤ)⟧) =
      Module.finrank k ((Spec (.of k)).residueField x) *
        IsLocalRing.bettiNumber ((Spec (.of k)).presheaf.stalk x)
          (IsLocalRing.ResidueField ((Spec (.of k)).presheaf.stalk x)) n :=
  (finite_and_finrank_hom_skyscraperObj k (𝟙 (Spec (.of k))) x isClosed_singleton n).2
