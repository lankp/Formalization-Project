/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
import Preliminaries.MoreOnAlgebra.AscentAlongRegularRingHom
public import Preliminaries.MoreOnAlgebra.RegularRingHom
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MoreOnMorphisms.RegularMorphism
import SchemeTheory.MoreOnMorphisms.RegularMorphism.Characterization
import SchemeTheory.MorphismsOfSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.Normal

/-!
# Regular morphisms to normal schemes

The source of a regular morphism from a locally Noetherian scheme to a normal locally Noetherian
scheme is normal ([Stacks, Tag 0BFK]).

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsRegular.isNormal_source`
* `AlgebraicGeometry.isNormal_spec_of_isRegularRingHom`: the case of a homomorphism of rings.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemmas 9.31, 9.32
  and 9.33.
* [Stacks Project, Tag 0BFK](https://stacks.math.columbia.edu/tag/0BFK)
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

/-- **Lemma 9.31 (1)** (`lem:vanishing-canonical-base-change-base`), normality; also the first claim
of **Lemma 9.32** (`lem:vanishing-klt-base-change`), "Then $W^\prime$ is normal", under the same
assumptions.

Source statement: "Let $W$ be a normal excellent Noetherian scheme over $\mathbb{Q}$ with a
dualizing complex $\omega^\bullet_W$.  Consider a regular morphism $p\colon W^\prime \to W$ with
$W^\prime$ Noetherian and excellent.  [...]  The scheme $W^\prime$ is normal."

Both schemes only have to be locally Noetherian. -/
@[paper Lan26m "lem:vanishing-canonical-base-change-base" "(normality)",
  paper Lan26m "lem:vanishing-klt-base-change" "(normality)"]
theorem Scheme.Hom.IsRegular.isNormal_source [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsNormal Y] (hp : p.IsRegular) : IsNormal X := by
  have hreg := ((p.regular_tfae fun y ↦ isLocallyNoetherian_fiber p y).out 1 3).1 hp
  have key (x : X) : ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ V : Y.affineOpens, U.1 ≤ p ⁻¹ᵁ V.1 := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p x)) isOpen_univ
    obtain ⟨_, ⟨U, hU, rfl⟩, hx', h⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (u := (p ⁻¹ᵁ V : Set X)) hx (p ⁻¹ᵁ V).isOpen
    exact ⟨⟨U, hU⟩, hx', ⟨V, hV⟩, h⟩
  choose U hU V hUV using key
  have hcov : IsOpenCover fun x ↦ (U x : X.Opens) :=
    .mk (top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨x, hU x⟩)
  have hX : IsNormal X ↔ ∃ (I : Type u) (U : I → X.affineOpens),
      IsOpenCover (fun i ↦ (U i : X.Opens)) ∧ ∀ i, IsNormalRing Γ(X, U i) :=
    (isNormal_tfae X).out 1 3
  refine hX.2 ⟨X, U, hcov, fun x ↦ ?_⟩
  have hY : IsNormal Y ↔ ∀ V : Y.affineOpens, IsNormalRing Γ(Y, V) := (isNormal_tfae Y).out 1 2
  have h := hreg (U x) (U x).2 (V x) (V x).2 (hUV x)
  have : IsNoetherianRing Γ(Y, V x) := IsLocallyNoetherian.component_noetherian (V x)
  have : IsNoetherianRing Γ(X, U x) := IsLocallyNoetherian.component_noetherian (U x)
  algebraize [(p.appLE (V x) (U x) (hUV x)).hom]
  have h' := RingHom.isRegular_algebraMap_iff.1 h
  have : Module.Flat ↑Γ(Y, V x) ↑Γ(X, U x) := h'.1
  exact isNormalRing_of_flat_of_isGeometricallyRegular_fiber _ _ (hY.1 ‹_› (V x))
    fun q _ ↦ (h'.2 q).2

/-- **Lemma 9.33 (2)** (`lem:regular-klt-pair`), normality.

Source statement: "Suppose that $S$ is normal [...].  Let $S \to S^\prime$ be [a regular local
homomorphism to an excellent Noetherian local ring].  [...]  Then $S^\prime$ is normal".

The rings only have to be Noetherian, and the homomorphism need not be local.  The second claim of
the lemma, that $(\operatorname{Spec}(S^\prime), p^\ast\Delta_S)$ is klt, is not stated here. -/
@[paper Lan26m "lem:regular-klt-pair" "(normality)"]
theorem isNormal_spec_of_isRegularRingHom {S S' : CommRingCat.{u}} [IsNoetherianRing S]
    [IsNoetherianRing S'] [IsNormal (Spec S)] (φ : S ⟶ S') (hφ : RingHom.IsRegular φ.hom) :
    IsNormal (Spec S') :=
  ((isRegular_specMap_iff φ).2 hφ).isNormal_source

end AlgebraicGeometry
