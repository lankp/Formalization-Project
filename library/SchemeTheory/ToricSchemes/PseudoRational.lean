/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import SchemeTheory.ToricSchemes.CanonicalForms
public import SchemeTheory.ToricSchemes.Fan
public import SchemeTheory.Varieties.BirationalForms

import Preliminaries.CommutativeAlgebra.CohenMacaulay.Ring
import SchemeTheory.PropertiesOfSchemes.NormalStalkDvr
import SchemeTheory.ToricSchemes.DualConeRing
import SchemeTheory.ToricSchemes.MonoidSubalgebra

/-!
# Toric varieties have pseudo-rational singularities

Let `Z` be a normal toric variety over an algebraically closed field `k`.  Then `Z` is
Cohen-Macaulay.  If `Z'` is a normal integral scheme over `k` and `g : Z' ⟶ Z` is dominant, then the
canonical forms of `Z` at the image of a point `z'` of codimension one of `Z'` become forms of the
local ring at `z'`.  Hence `Z` has pseudo-rational singularities.

## Main results

* `DCAG.Toric.isCohenMacaulay_of_isToricVariety`: toric varieties are Cohen-Macaulay.
* `DCAG.Toric.pullbackForms_mem_integralForms_stalk_of_isToricVariety`: the canonical
  forms at the image of a point of codimension one.
* `DCAG.Toric.hasPseudoRationalSingularities_of_isToricVariety`: toric varieties have
  pseudo-rational singularities.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, Cohen-Macaulay scheme, pseudo-rational singularity
-/

@[expose] public section

open Module AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct KaehlerDifferential

universe u

namespace DCAG.Toric

section CohenMacaulay

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z]

/-- Every point of a normal toric variety over an algebraically closed field lies in the image of an
open immersion of $\mathrm{Spec}\,k[σ^∨ ∩ M]$, for a rational cone `σ`, whose restriction to the
torus is the given one. -/
theorem exists_isRationalCone_mem_opensRange (i : splitTorus k M ⟶ Z) [IsToricVariety i]
    (z : Z.left) : ∃ (σ : PointedCone ℝ (ℝ ⊗[ℤ] Dual ℤ M)) (_ : IsRationalCone σ)
      (j : Spec (.of (monoidSubalgebra k (dualMonoid σ))) ⟶ Z.left) (_ : IsOpenImmersion j),
      z ∈ j.opensRange ∧
        Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ)).val.toRingHom) ≫ j =
          i.left := by
  obtain ⟨𝒰, -, h𝒰, hcov⟩ := exists_finite_cover i
  obtain ⟨W, hW, hz⟩ := hcov z
  obtain ⟨h1, h2, h3⟩ := h𝒰 W hW
  obtain ⟨j, hj, hjW, h⟩ := exists_isOpenImmersion_spec i h1 h2 h3
  exact ⟨_, isRationalCone_coneOf i h1 h2 h3, j, hj, hjW.symm ▸ hz, h⟩

/-- A normal toric variety over an algebraically closed field is Cohen-Macaulay
[Dan78, Theorem 3.4]. -/
private theorem isCohenMacaulay_of_isToricVariety_splitTorus (i : splitTorus k M ⟶ Z)
    [IsToricVariety i] : IsCohenMacaulay Z.left := by
  rw [isCohenMacaulay_iff]
  intro z
  obtain ⟨σ, hσ, j, _, hz, -⟩ := exists_isRationalCone_mem_opensRange i z
  have := isNoetherianRing_monoidSubalgebra k hσ
  let e : monoidSubalgebra k (dualMonoid σ) ≃+* Γ(Z.left, j ''ᵁ ⊤) :=
    ((Scheme.ΓSpecIso _).symm ≪≫ (j.appIso ⊤).symm).commRingCatIsoToRingEquiv
  have hzj : z ∈ j ''ᵁ ⊤ := by rwa [j.image_top_eq_opensRange]
  have hN := isNoetherianRing_of_ringEquiv _ e
  exact ⟨⟨j ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion j⟩, hzj, hN,
    (isCohenMacaulayRing_iff_isCohenMacaulay _).2 (.of_ringEquiv e
      ((isCohenMacaulayRing_iff_isCohenMacaulay _).1 (isCohenMacaulayRing_monoidSubalgebra k hσ)))⟩

omit [Module.Free ℤ M] [Module.Finite ℤ M] [ModObj (splitTorus k M) Z] in
/-- A normal toric variety over an algebraically closed field is Cohen-Macaulay
[Dan78, Theorem 3.4]. -/
theorem isCohenMacaulay_of_isToricVariety {T : Over (Spec (.of k))} [GrpObj T] [IsSplitTorus k T]
    [ModObj T Z] (i : T ⟶ Z) [IsToricVariety i] : IsCohenMacaulay Z.left := by
  obtain ⟨M, _, _, _, e, _⟩ := IsSplitTorus.exists_iso (k := k) (T := T)
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  let := Mod.scalarRestriction e.symm.hom Z
  have := isToricVariety_scalarRestriction e.symm i
  exact isCohenMacaulay_of_isToricVariety_splitTorus (e.symm.hom ≫ i)

end CohenMacaulay

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Z Z' : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (f : Z ⟶ Spec (.of k))
  {i : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z} [IsOpenImmersion i]
  (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]
  {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)} (hσ : IsRationalCone σ)
  (j : Spec (.of (monoidSubalgebra k (dualMonoid σ))) ⟶ Z) [IsOpenImmersion j]
  (hj : Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ)).val.toRingHom) ≫ j = i)
  (d : ℕ) (hd : finrank ℤ M = d)
  [IsIntegral Z'] [IsNormal Z'] [IsLocallyNoetherian Z'] (g : Z' ⟶ Z) [IsDominant g]

include hj in
omit [Module.Free ℤ M] [Module.Finite ℤ M] [IsLocallyNoetherian Z] [Archimedean F] in
/-- The characters in the dual cone are regular at the points of the open subscheme $U_σ$. -/
theorem character_mem_regularAt {v : M} (hv : v ∈ dualMonoid σ) {z : Z}
    (hz : z ∈ j.opensRange) :
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    (character k Z.functionField v : Z.functionField) ∈ Z.regularAt z := by
  let : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
  let a : monoidSubalgebra k (dualMonoid σ) := ⟨.single v 1, single_one_mem_monoidSubalgebra.2 hv⟩
  have ha : (character k Z.functionField v : Z.functionField) = j.toFunctionField a :=
    (coe_character ..).trans (j.toFunctionField_comp i hj a)
  exact ha ▸ j.toFunctionField_mem_regularAt a hz

/-- Let a linear map over `K` take the elements of a set into a submodule over `B`, and let the
elements of `A` be, in `L`, in the image of `B`.  Then it takes the `A`-span of the set into this
submodule. -/
private theorem map_mem_of_mem_span_of_range {A K L B V W : Type*} [CommRing A] [CommRing K]
    [Algebra A K] [CommRing L] [Algebra K L] [CommRing B] [Algebra B L] [AddCommGroup V]
    [Module K V] [Module A V] [IsScalarTower A K V] [AddCommGroup W] [Module K W] [Module L W]
    [IsScalarTower K L W] [Module B W] [IsScalarTower B L W]
    (hA : ∀ a : A, algebraMap K L (algebraMap A K a) ∈ Set.range (algebraMap B L)) (φ : V →ₗ[K] W)
    (N : Submodule B W) {s : Set V} (hs : ∀ v ∈ s, φ v ∈ N) {v : V} (hv : v ∈ Submodule.span A s) :
    φ v ∈ N := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact hs v hv
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    obtain ⟨r', hr'⟩ := hA r
    have h : φ (r • x) = r' • φ x := by
      rw [← algebraMap_smul L r', hr', algebraMap_smul, ← map_smul, algebraMap_smul]
    exact h ▸ N.smul_mem _ hx

include hi hσ hj hd in
/-- Let `g : Z' ⟶ Z` be a dominant morphism from a normal integral scheme and `z'` a point of
codimension one of `Z'` whose image lies in the open subscheme $U_σ$ of the toric variety `Z`.  Then
the canonical forms of `Z` at the image of `z'` are forms of the local ring at `z'`. -/
theorem pullbackForms_mem_integralForms_stalk {z' : Z'} (hz : Order.coheight z' = 1)
    (hzj : g z' ∈ j.opensRange) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := Scheme.algebraStalkOfField k (g ≫ f) (genericPoint Z')
    letI := Scheme.algebraStalkOfField k (g ≫ f) z'
    haveI := Scheme.isScalarTower_algebraStalkOfField k (g ≫ f) z'
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      (∃ W : Z.Opens, g z' ∈ W ∧
        Scheme.genericSection Z _ W ω ∈ (Scheme.canonicalForms k f d).obj (op W)) →
      Scheme.pullbackForms k f g d ω ∈
        KaehlerDifferential.integralForms k (Z'.presheaf.stalk z') Z'.functionField d := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  let : Algebra k Z'.functionField := Scheme.algebraStalkOfField k (g ≫ f) (genericPoint Z')
  let : Algebra Z.functionField Z'.functionField := g.functionFieldMap.hom.toAlgebra
  have := Scheme.isScalarTower_functionFieldMap k f g
  let := Scheme.algebraStalkOfField k (g ≫ f) z'
  have := Scheme.isScalarTower_algebraStalkOfField k (g ≫ f) z'
  let : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
  let : Algebra (AddMonoidAlgebra k M) Z'.functionField :=
    (g.functionFieldMap.hom.comp i.toFunctionField).toAlgebra
  have : IsScalarTower (AddMonoidAlgebra k M) Z.functionField Z'.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  let b : Basis (Fin d) ℤ M := finBasisOfFinrankEq ℤ M hd
  intro ω hω
  rw [Scheme.pullbackForms_apply]
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hz
  rw [exists_genericSection_mem_canonicalForms_iff_mem_span f i hi hσ j hj b hzj] at hω
  have hreg {x : Z.functionField} (hx : x ∈ Z.regularAt (g z')) :
      algebraMap Z.functionField Z'.functionField x ∈
        Set.range (algebraMap (Z'.presheaf.stalk z') Z'.functionField) :=
    Scheme.functionFieldMap_mem_regularAt g hx
  refine map_mem_of_mem_span_of_range (fun a ↦ hreg ⟨a, rfl⟩)
    (KaehlerDifferential.mapExteriorPower k Z.functionField Z'.functionField d) _ ?_ hω
  rintro _ ⟨u, hu, rfl⟩
  rw [map_smul, mapExteriorPower_torusForm, ← algebraMap_smul Z'.functionField,
    algebraMap_character]
  refine hσ.character_smul_torusForm_mem_integralForms b (Z'.presheaf.stalk z') (fun v hv ↦ ?_) hu
  rw [← algebraMap_character k Z.functionField]
  exact hreg (character_mem_regularAt j hj hv hzj)

omit [Module.Finite ℤ M] [Module.Free ℤ M] [IsLocallyNoetherian Z] in
include hi in
/-- The rank of the character lattice of a toric variety over a perfect field is the dimension of
the variety. -/
theorem finrank_eq_of_topologicalKrullDim_eq [PerfectField k] [Module.Free ℤ M] [Module.Finite ℤ M]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) : finrank ℤ M = d := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  let : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
  have := Scheme.Hom.isScalarTower_toFunctionField f i hi
  have := i.isFractionRing_toFunctionField
  obtain ⟨e, -⟩ := exists_basis_eq_dlogCharacter k Z.functionField (finBasis ℤ M)
  rw [← (Scheme.finrank_kaehlerDifferential_functionField k f hd).2.1, finrank_eq_card_basis e,
    Fintype.card_fin]

/-- The rank of the character lattice of a toric variety is the dimension of the variety. -/
theorem finrank_eq_of_isToricVariety [PerfectField k] {Z : Over (Spec (.of k))}
    [ModObj (splitTorus k M) Z] (i : splitTorus k M ⟶ Z) [h : IsToricVariety i] {d : ℕ}
    (hd : topologicalKrullDim Z.left = d) : finrank ℤ M = d :=
  have : IsOpenImmersion (X := Spec (.of (AddMonoidAlgebra k M))) i.left := h.toIsOpenImmersion
  finrank_eq_of_topologicalKrullDim_eq (i := i.left) Z.hom (Over.w i) hd

/-- Let `Z` be a normal toric variety of dimension `d` over an algebraically closed field `k`, and
`g : Z' ⟶ Z` a dominant morphism from a normal integral scheme.  For every point `z'` of codimension
one of `Z'`, the canonical forms of `Z` at the image of `z'` are forms of the local ring at `z'`. -/
private theorem pullbackForms_mem_integralForms_stalk_of_isToricVariety_splitTorus
    [IsAlgClosed k]
    {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z] (i : splitTorus k M ⟶ Z)
    [h : IsToricVariety i] {d : ℕ} (hd : topologicalKrullDim Z.left = d) (g : Z' ⟶ Z.left)
    [IsDominant g] {z' : Z'} (hz : Order.coheight z' = 1) :
    letI : Algebra k Z.left.functionField :=
      Scheme.algebraStalkOfField k Z.hom (genericPoint Z.left)
    letI : Algebra k Z'.functionField :=
      Scheme.algebraStalkOfField k (g ≫ Z.hom) (genericPoint Z')
    letI := Scheme.algebraStalkOfField k (g ≫ Z.hom) z'
    haveI := Scheme.isScalarTower_algebraStalkOfField k (g ≫ Z.hom) z'
    ∀ ω : ⋀[Z.left.functionField]^d Ω[Z.left.functionField⁄k],
      (∃ W : Z.left.Opens, g z' ∈ W ∧
        Scheme.genericSection Z.left _ W ω ∈ (Scheme.canonicalForms k Z.hom d).obj (op W)) →
      Scheme.pullbackForms k Z.hom g d ω ∈
        KaehlerDifferential.integralForms k (Z'.presheaf.stalk z') Z'.functionField d := by
  have hi : i.left ≫ Z.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) := Over.w i
  have : IsOpenImmersion (X := Spec (.of (AddMonoidAlgebra k M))) i.left := h.toIsOpenImmersion
  have := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have hM := finrank_eq_of_isToricVariety i hd
  have h := exists_isRationalCone_mem_opensRange i (g z')
  exact h.elim fun σ h ↦ h.elim fun hσ h ↦ h.elim fun j h ↦ h.elim fun _ h ↦
    pullbackForms_mem_integralForms_stalk (i := i.left) Z.hom hi hσ j h.2 d hM g hz h.1

/-- Let `Z` be a normal toric variety of dimension `d` over an algebraically closed field `k`, and
`g : Z' ⟶ Z` a dominant morphism from a normal integral scheme.  For every point `z'` of codimension
one of `Z'`, the canonical forms of `Z` at the image of `z'` are forms of the local ring at `z'`. -/
theorem pullbackForms_mem_integralForms_stalk_of_isToricVariety [IsAlgClosed k]
    {T Z : Over (Spec (.of k))} [GrpObj T] [IsSplitTorus k T] [ModObj T Z] (i : T ⟶ Z)
    [IsToricVariety i] {d : ℕ} (hd : topologicalKrullDim Z.left = d) (g : Z' ⟶ Z.left)
    [IsDominant g] {z' : Z'} (hz : Order.coheight z' = 1) :
    letI : Algebra k Z.left.functionField :=
      Scheme.algebraStalkOfField k Z.hom (genericPoint Z.left)
    letI : Algebra k Z'.functionField :=
      Scheme.algebraStalkOfField k (g ≫ Z.hom) (genericPoint Z')
    letI := Scheme.algebraStalkOfField k (g ≫ Z.hom) z'
    haveI := Scheme.isScalarTower_algebraStalkOfField k (g ≫ Z.hom) z'
    ∀ ω : ⋀[Z.left.functionField]^d Ω[Z.left.functionField⁄k],
      (∃ W : Z.left.Opens, g z' ∈ W ∧
        Scheme.genericSection Z.left _ W ω ∈ (Scheme.canonicalForms k Z.hom d).obj (op W)) →
      Scheme.pullbackForms k Z.hom g d ω ∈
        KaehlerDifferential.integralForms k (Z'.presheaf.stalk z') Z'.functionField d := by
  obtain ⟨M, _, _, _, e, _⟩ := IsSplitTorus.exists_iso (k := k) (T := T)
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  let := Mod.scalarRestriction e.symm.hom Z
  have := isToricVariety_scalarRestriction e.symm i
  exact pullbackForms_mem_integralForms_stalk_of_isToricVariety_splitTorus (e.symm.hom ≫ i) hd g
    hz

/-- **Lemma 5.8** (`lem:toric-pseudo-rational`): **toric varieties have pseudo-rational
singularities.**  A normal toric variety `Z` of dimension `d` over an algebraically closed field is
Cohen-Macaulay, and for every proper birational morphism `g : Z' ⟶ Z` from a normal integral scheme
the canonical forms of `Z` are the pushforward of those of `Z'`.

Source statement: "Let $k$ be an algebraically closed field and $Z$ a proper toric variety over $k$.
Then $Z$ has pseudo-rational singularities."

Here `Z` need not be proper. -/
@[paper Lan26n "lem:toric-pseudo-rational"]
theorem hasPseudoRationalSingularities_of_isToricVariety {k : Type u} [Field k] [IsAlgClosed k]
    {T Z : Over (Spec (.of k))} [GrpObj T] [IsSplitTorus k T] [ModObj T Z] (i : T ⟶ Z)
    [IsToricVariety i] {d : ℕ} (hd : topologicalKrullDim Z.left = d) :
    Scheme.HasPseudoRationalSingularities k Z.hom d where
  isCohenMacaulay := isCohenMacaulay_of_isToricVariety i
  pushforwardCanonicalForms_eq Y g _ _ _ _ hg := by
    have := LocallyOfFiniteType.isLocallyNoetherian (g ≫ Z.hom)
    exact (Scheme.pushforwardCanonicalForms_eq_iff k Z.hom g d hg).2 fun y hy U β hU hβ ↦
      pullbackForms_mem_integralForms_stalk_of_isToricVariety i hd g hy β ⟨U, hU, hβ⟩

end DCAG.Toric
