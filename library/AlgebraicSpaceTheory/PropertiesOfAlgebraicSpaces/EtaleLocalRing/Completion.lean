/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.Source
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.StrictHenselization
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import Preliminaries.CommutativeAlgebra.Henselian.CompletionStrictHenselization

/-!
# The completion of the étale local ring

Let `X` be a Noetherian algebraic space, `x` a geometric point of `X`, `a : U ⟶ X` an étale morphism
from a scheme and `u` a point of `U` below `x`.  The completion of the étale local ring `𝒪_{X,x}` is
the completion of the strict henselization of the completion of `𝒪_{U,u}`; it is a complete
Noetherian local ring of the dimension of `𝒪_{U,u}`, flat over `𝒪_{U,u}`; and it depends only on the
point below `x`.

## Main results

* `DCAG.AlgebraicSpace.exists_adicCompletion_etaleLocalRing_ringEquiv`: the isomorphism.
* `DCAG.AlgebraicSpace.isNoetherianRing_and_isAdicComplete_adicCompletion_etaleLocalRing`:
  the properties of the completion.
* `DCAG.AlgebraicSpace.nonempty_adicCompletion_etaleLocalRing_ringEquiv_of_image_eq`: the
  completion depends only on the point.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.18 (5).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04KF and 06LJ.

## Tags

étale local ring, strict henselization, completion
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing

universe u v w

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}

/-- The local rings of a scheme étale over a Noetherian algebraic space are Noetherian. -/
theorem isNoetherianRing_stalk_of_isEtale (hX : IsNoetherianSpace X)
    (ha : Space.IsEtale B S hS a.hom) (u : (BigFppfOver.toScheme B S hS).obj U) :
    IsNoetherianRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) := by
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS _ (fun U : Scheme.{u} ↦ IsLocallyNoetherian U) X.2).1
      hX.2.2 U a.hom ((isEtale_iff_presheaf_of_yoneda B S hS _).1 ha)
  infer_instance

section

variable (ha : Space.IsEtale B S hS a.hom)
  {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
  (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (hX : IsNoetherianSpace X)
  (k : Type v) [Field k]
  [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
  [sepk : IsSepClosure (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]

include ha hu hX in
/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (5), the isomorphism: let `a : U ⟶ X` be
an étale morphism from a scheme to a Noetherian algebraic space, `u` a point of `U`, `x` a geometric
point of `X` over the image of `u`, and `k` a separable closure of `κ(u)`. The ring `𝒪_{U,u}` is
Noetherian, and the canonical homomorphism `φ : 𝒪_{U,u} ⟶ 𝒪_{X,x}` is a strict henselization with
residue field `k` with the following property. Let `T` be a strict henselization of the
completion of `𝒪_{U,u}` with respect to the same `κ(u) ⊆ k`. Then the completions of `𝒪_{X,x}` and
`T` are isomorphic over `𝒪_{U,u}`.

Source statement: "There exists an isomorphism $\widehat{\mathcal{O}_{X,\overline{x}}} \cong
\widehat{(\widehat{\mathcal{O}_{U,u}})^{\textrm{sh}}}$." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-completion"]
theorem exists_adicCompletion_etaleLocalRing_ringEquiv :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x)
      (_ : IsNoetherianRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)),
      letI := φ.toAlgebra
      letI R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
      IsCanonicalStalkHom ha x φ ∧ IsHenselization R k (etaleLocalRing B S hS X.1 x) ∧
      ∀ (T : Type w) [CommRing T] [IsLocalRing T] [Algebra (AdicCompletion (maximalIdeal R) R) T]
        [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) k]
        [IsHenselization (AdicCompletion (maximalIdeal R) R) k T],
        (∀ z, algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) k
          (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) z) =
            algebraMap (ResidueField R) k z) →
        ∃ E : AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
            (etaleLocalRing B S hS X.1 x) ≃+* AdicCompletion (maximalIdeal T) T,
          ∀ r : R, E (algebraMap _ _ (φ r)) =
            algebraMap T _
              (algebraMap _ T (algebraMap R (AdicCompletion (maximalIdeal R) R) r)) := by
  obtain ⟨φ, hcan, hφ⟩ := exists_isHenselization_etaleLocalRing ha x hu k
  let R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
  have hR : IsNoetherianRing R := isNoetherianRing_stalk_of_isEtale hX ha u
  let := φ.toAlgebra
  have : IsHenselization R k (etaleLocalRing B S hS X.1 x) := hφ
  refine ⟨φ, hR, hcan, hφ, fun T _ _ _ _ _ hk ↦ ?_⟩
  exact IsHenselization.exists_adicCompletion_ringEquiv_over_adicCompletion (R := R)
    (A := etaleLocalRing B S hS X.1 x) (A' := T) hk

include ha hu hX in
/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (5), the second and third assertions: in
the situation of `exists_adicCompletion_etaleLocalRing_ringEquiv`, the completion of `𝒪_{X,x}` is a
complete Noetherian local ring of the dimension of `𝒪_{U,u}` with residue field `k`, and the
canonical homomorphism from `𝒪_{U,u}` is flat and local, and the maximal ideal of `𝒪_{U,u}`
generates that of the completion.

Source statement: "This ring is a complete Noetherian local ring of dimension $\dim
\mathcal{O}_{U,u}$, and its residue field is a separable closure of $\kappa(u)$. Moreover, the
canonical homomorphism $\mathcal{O}_{U,u} \to \widehat{\mathcal{O}_{X,\overline{x}}}$ is a flat
local homomorphism which maps the maximal ideal to a set of generators of the maximal ideal." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-completion" "(properties)"]
theorem isNoetherianRing_and_isAdicComplete_adicCompletion_etaleLocalRing :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x)
      (_ : IsLocalRing (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
        (etaleLocalRing B S hS X.1 x))),
      letI := φ.toAlgebra
      letI R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
      letI A := etaleLocalRing B S hS X.1 x
      letI c := (algebraMap A (AdicCompletion (maximalIdeal A) A)).comp φ
      IsCanonicalStalkHom ha x φ ∧ IsHenselization R k A ∧
      IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
        (AdicCompletion (maximalIdeal A) A) ∧
      ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim R ∧
      (∃ e : k ≃+* ResidueField (AdicCompletion (maximalIdeal A) A),
        ∀ r, e (algebraMap (ResidueField R) k (residue R r)) = residue _ (c r)) ∧
      c.Flat ∧ IsLocalHom c ∧
      (maximalIdeal R).map c = maximalIdeal (AdicCompletion (maximalIdeal A) A) := by
  obtain ⟨φ, hcan, hφ⟩ := exists_isHenselization_etaleLocalRing ha x hu k
  let R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
  have : IsNoetherianRing R := isNoetherianRing_stalk_of_isEtale hX ha u
  let := φ.toAlgebra
  have : IsHenselization R k (etaleLocalRing B S hS X.1 x) := hφ
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    IsHenselization.isNoetherianRing_and_isAdicComplete_adicCompletion R
      (etaleLocalRing B S hS X.1 x) k
  have hc := (local_hom_TFAE ((algebraMap _ (AdicCompletion (maximalIdeal
    (etaleLocalRing B S hS X.1 x)) (etaleLocalRing B S hS X.1 x))).comp φ)).out 1 3
  exact ⟨φ, h₁, hcan, hφ, h₂, h₃, h₄, h₆, h₇, hc.2 h₅.le, h₅⟩

end

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (5), the last assertion: the completions
of the étale local rings of an algebraic space at two geometric points over the same point are
isomorphic.  The space need not be Noetherian.

Source statement: "This ring depends only on $x$ up to isomorphism." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-completion" "(uniqueness)"]
theorem nonempty_adicCompletion_etaleLocalRing_ringEquiv_of_image_eq
    {x x' : GeometricPoint B S hS X.1} (h : x.image = x'.image) :
    Nonempty (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
      (etaleLocalRing B S hS X.1 x) ≃+*
        AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x'))
          (etaleLocalRing B S hS X.1 x')) := by
  obtain ⟨U, b, -, hb, w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x.image
  let a : Space.yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk b
  have ha : Space.IsEtale B S hS a.hom := (isEtale_iff_presheaf_of_yoneda B S hS _).2 hb
  let u := pointsEquivScheme B S hS U w
  have hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image :=
    (congrArg _ (Equiv.symm_apply_apply _ _)).trans hw
  let R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
  let k := SeparableClosure (ResidueField R)
  obtain ⟨φ, -, hφ⟩ := exists_isHenselization_etaleLocalRing ha x hu k
  obtain ⟨φ', -, hφ'⟩ := exists_isHenselization_etaleLocalRing ha x' (hu.trans h) k
  let := φ.toAlgebra
  let := φ'.toAlgebra
  have : IsHenselization R k (etaleLocalRing B S hS X.1 x) := hφ
  have : IsHenselization R k (etaleLocalRing B S hS X.1 x') := hφ'
  exact IsHenselization.nonempty_adicCompletion_ringEquiv (R := R) k _

end DCAG.AlgebraicSpace
