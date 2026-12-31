/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartLocalRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentCongrNaturality

/-!
# Maps of quadruples on two members of an open covering

Let `f : T ⟶ S` be a morphism, `𝒜` a graded algebra on `S` and `L` an invertible sheaf on `T`. A map
`ψ` of a quadruple on an open of `T` gives morphisms to the restrictions of the powers of `L`. The
morphisms given by two such maps agree on the intersection of the opens if the invertible sheaves
and the maps correspond there.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chartLocalPullback`: the morphisms of inverse images
  given by components on an open.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.refineChartIso`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.refineApp`: the isomorphism of invertible sheaves
  and the components on a smaller open.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.twisting_app_comp_congrIso_witness`: the
  maps of strictly equivalent quadruples correspond.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.transport_chartLocalPullback`: the restriction of
  the morphisms to a smaller open.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.localApp_chartLocalApp_eq`: the agreement on the
  intersection.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T S V' V'' : Scheme.{u}}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

namespace Quadruple

/-- For strictly equivalent quadruples, the component of degree `n` of `ψ`, followed by the `n`-th
power of the isomorphism of the invertible sheaves, is that of `ψ'`. -/
theorem twisting_app_comp_congrIso_witness {f : T ⟶ S} {P Q : Quadruple f A d}
    (h : StrictlyEquivalent P Q) (n : ℤ) :
    P.twisting.app n ≫ (congrIso (witness h) n).hom = Q.twisting.app n := by
  have hone : (laurentWitness h).hom.app 1 ≫ (oneIsoL Q.L).hom =
      (oneIsoL P.L).hom ≫ (witness h).hom := by
    have h1 : (laurentWitness h).hom.app 1 = P.oneIso.hom ≫ (witness h).hom ≫ Q.oneIso.inv :=
      laurentWitness_app_one h
    rw [h1]
    simp
  have hone' : (laurentCongrIso (witness h)).hom.app 1 ≫ (oneIsoL Q.L).hom =
      (oneIsoL P.L).hom ≫ (witness h).hom := by
    rw [laurentCongrIso_app_one]
    simp
  have key := laurent_app_eq_of_app_one hone hone' n
  refine Eq.trans (congrArg (fun z ↦ P.twisting.app n ≫ z)
    ((key.trans (laurentCongrIso_app (witness h) n)).symm)) ?_
  exact twisting_app_comp_laurentWitness h n

/-- For quadruples that are strictly equivalent over an equality of morphisms, the component of
degree `n` of `ψ`, followed by the `n`-th power of the isomorphism of the invertible sheaves, is
that of `ψ'`. -/
theorem twisting_app_comp_congrIso_witnessOver {g g' : T ⟶ S} {h : g = g'}
    {P : Quadruple g A d} {Q : Quadruple g' A d} (e : StrictlyEquivalentOver h P Q) (n : ℤ) :
    P.twisting.app n ≫ (congrIso (witnessOver e) n).hom =
      (Scheme.Modules.pullbackCongr h).hom.app (A.piece (n * d)) ≫ Q.twisting.app n := by
  subst h
  rw [ModuleHomGlue.pullbackCongr_rfl, witnessOver_rfl]
  simp only [Iso.refl_hom]
  exact twisting_app_comp_congrIso_witness _ n

end Quadruple

/-! ### The morphisms given by components on an open -/

section Local

/-- Let `a : V' ⟶ T` be a morphism and `a^*L ≅ L'` an isomorphism. Components on `V'` with values in
the powers of `L'` give morphisms from the inverse images `a^*(f^*𝒜_{id})` to `a^*(L^{⊗i})`. -/
def chartLocalPullback (f : T ⟶ S) (a : V' ⟶ T)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V'.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible V'.toRingedSpace.presheaf (isSheafStruct V') L']
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L')
    (q : ∀ i : ℤ, (pullbackFunctor (ringedSpaceHom (a ≫ f))).obj (A.piece (i * d)) ⟶
      (laurent L').piece i) (i : ℤ) :
    (Scheme.Modules.pullback a).obj
        ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d))) ⟶
      (Scheme.Modules.pullback a).obj ((laurent L).piece i) :=
  (Scheme.Modules.pullbackComp a f).hom.app (A.piece (i * d)) ≫ q i ≫
    (laurentPullbackCongrIso a L e i).inv

/-- For an open immersion, the morphisms of restrictions given by components correspond to these
morphisms of inverse images. -/
theorem chartLocalApp_eq_ofPullback_chartLocalPullback (f : T ⟶ S) (a : V' ⟶ T)
    [IsOpenImmersion a]
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V'.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible V'.toRingedSpace.presheaf (isSheafStruct V') L']
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L')
    (q : ∀ i : ℤ, (pullbackFunctor (ringedSpaceHom (a ≫ f))).obj (A.piece (i * d)) ⟶
      (laurent L').piece i) (i : ℤ) :
    chartLocalApp f a A d L e q i =
      ModuleHomGlue.ofPullback a (chartLocalPullback f a A d L e q i) :=
  chartLocalApp_eq_ofPullback f a A d L e q i

/-- Let `a ∘ k = b`. An isomorphism `a^*L ≅ L'` gives an isomorphism `b^*L ≅ k^*L'`. -/
def refineChartIso (a : V' ⟶ T) (k : V'' ⟶ V') {b : V'' ⟶ T} (hk : k ≫ a = b)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V'.toRingedSpace)}
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L') :
    (pullbackFunctor (ringedSpaceHom b)).obj L ≅
      (pullbackFunctor (ringedSpaceHom k)).obj L' :=
  ((Scheme.Modules.pullbackCongr hk).app L).symm ≪≫ compCongrIso a k L e

/-- A composite of three morphisms, one of them a composite of three, rewritten with commutative
squares on both sides. -/
private theorem transportCollapse {C : Type*} [Category C]
    {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C}
    (cc : X₁ ⟶ X₂) (pc : X₂ ⟶ X₃) (q : X₃ ⟶ Y₁) (lA : Y₁ ⟶ Y₂) (cm : Y₂ ⟶ Y₃)
    (m : X₂ ⟶ Y₂) (cmb : X₁ ≅ X₄) (ccb : X₄ ⟶ X₃) (lp : Y₁ ⟶ Y₄) (lB : Y₄ ⟶ Y₃)
    (q' : X₄ ⟶ Y₄)
    (hm : m = pc ≫ q ≫ lA) (h1 : cmb.inv ≫ cc ≫ pc = ccb) (h2 : ccb ≫ q ≫ lp = q')
    (h3 : lA ≫ cm = lp ≫ lB) :
    cc ≫ m ≫ cm = cmb.hom ≫ q' ≫ lB := by
  subst hm
  subst h2
  simp only [Category.assoc]
  rw [← h3, ← h1]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Let `b` be the composite of `k : V'' ⟶ V'` and `a : V' ⟶ T`. These are the components on `V''`
of the inverse image under `k` of a map `ψ` on `V'`. -/
def refineApp (f : T ⟶ S) (a : V' ⟶ T) (k : V'' ⟶ V') {b : V'' ⟶ T} (hb : b ≫ f = k ≫ a ≫ f)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    {L' : SheafOfModules.{u} (structureRingSheaf V'.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible V'.toRingedSpace.presheaf (isSheafStruct V') L']
    (ψ : Twisting (a ≫ f) A d L') (j : ℤ) :
    (pullbackFunctor (ringedSpaceHom (b ≫ f))).obj (A.piece (j * d)) ⟶
      (laurent ((pullbackFunctor (ringedSpaceHom k)).obj L')).piece j :=
  (Scheme.Modules.pullbackCongr hb).hom.app (A.piece (j * d)) ≫ (ψ.pullback k).app j

/-- If `v ∘ u = c ∘ D` and `c` followed by `w` is the identity, then `w ∘ v ∘ u = D`. -/
private theorem cancelThroughUnit {C : Type*} [Category C] {X Y Z W : C}
    (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ W) (D : X ⟶ W) (c : W ⟶ Z)
    (h : u ≫ v = D ≫ c) (hc : c ≫ w = CategoryStruct.id W) : u ≫ v ≫ w = D := by
  rw [← Category.assoc, h, Category.assoc, hc, Category.comp_id]

/-- For `b = a ∘ k` the isomorphism `b^*L ≅ k^*L'` is the one of the composite. -/
private theorem refineChartIso_rfl (a : V' ⟶ T) (k : V'' ⟶ V')
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V'.toRingedSpace)}
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L') :
    refineChartIso a k (rfl : k ≫ a = k ≫ a) L e = compCongrIso a k L e := by
  have hrefl : ((Iso.refl (Scheme.Modules.pullback (k ≫ a))).app L).symm =
      Iso.refl ((Scheme.Modules.pullback (k ≫ a)).obj L) := rfl
  rw [refineChartIso, ModuleHomGlue.pullbackCongr_rfl, hrefl]
  exact Iso.refl_trans _

/-- The isomorphisms of the composition law for the inverse image under three morphisms are
associative. -/
private theorem compCmp_inv_comp_compComparison_comp_map (f : T ⟶ S) (a : V' ⟶ T)
    (k : V'' ⟶ V') (M : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    (compCmp (k ≫ a) f M).inv ≫
        compComparison k a ((pullbackFunctor (ringedSpaceHom f)).obj M) ≫
        (pullbackFunctor (ringedSpaceHom k)).map ((compCmp a f M).hom) =
      compComparison k (a ≫ f) M := by
  have hca : (compCmp (k ≫ a) f M).inv ≫
        compComparison k a ((pullbackFunctor (ringedSpaceHom f)).obj M) =
      compComparison k (a ≫ f) M ≫
        (pullbackFunctor (ringedSpaceHom k)).map (compComparison a f M) := by
    rw [← compComparison_eq_compCmp_inv]
    exact compComparison_assoc k a f M
  exact cancelThroughUnit _ _ _ _ _ hca
    (((pullbackFunctor (ringedSpaceHom k)).map_comp _ _).symm.trans
      ((congrArg (pullbackFunctor (ringedSpaceHom k)).map
          (compComparison_comp_compCmp a f M)).trans
        ((pullbackFunctor (ringedSpaceHom k)).map_id _)))

/-- The inverse image under `k` of the inverse of `a^*(L^{⊗i}) ≅ L'^{⊗i}`, in terms of the
isomorphism for the composite. -/
private theorem map_laurentPullbackCongrIso_inv_comp_compCmp (a : V' ⟶ T) (k : V'' ⟶ V')
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V'.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible V'.toRingedSpace.presheaf (isSheafStruct V') L']
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L') (i : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).map (laurentPullbackCongrIso a L e i).inv ≫
        (compCmp k a ((laurent L).piece i)).hom =
      laurentPullback k L' i ≫
        (laurentPullbackCongrIso (k ≫ a) L (compCongrIso a k L e) i).inv := by
  refine (Iso.eq_comp_inv _).mpr ?_
  rw [Category.assoc, laurentPullbackCongrIso_pullback a k L e i, ← Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Let `b` be the composite of `k : V'' ⟶ V'` and `a : V' ⟶ T`. The inverse images under `k` of the
morphisms given by a map `ψ` on `V'` are the morphisms given by the inverse image of `ψ`. -/
theorem transport_chartLocalPullback (f : T ⟶ S) (a : V' ⟶ T) (k : V'' ⟶ V')
    {b : V'' ⟶ T} (hk : k ≫ a = b) (hb : b ≫ f = k ≫ a ≫ f)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V'.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible V'.toRingedSpace.presheaf (isSheafStruct V') L']
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L') (ψ : Twisting (a ≫ f) A d L')
    (i : ℤ) :
    (Scheme.Modules.pullbackCongr hk).inv.app
          ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d))) ≫
        (Scheme.Modules.pullbackComp k a).inv.app
          ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d))) ≫
        (Scheme.Modules.pullback k).map (chartLocalPullback f a A d L e ψ.app i) ≫
        (Scheme.Modules.pullbackComp k a).hom.app ((laurent L).piece i) ≫
        (Scheme.Modules.pullbackCongr hk).hom.app ((laurent L).piece i) =
      chartLocalPullback f b A d L (refineChartIso a k hk L e)
        (refineApp f a k hb A d ψ) i := by
  subst hk
  have hid : (Scheme.Modules.pullbackCongr (rfl : k ≫ a = k ≫ a)) =
      Iso.refl (Scheme.Modules.pullback (k ≫ a)) := ModuleHomGlue.pullbackCongr_rfl
  have hcongr : (Scheme.Modules.pullbackCongr hb) =
      Iso.refl (Scheme.Modules.pullback (k ≫ a ≫ f)) := ModuleHomGlue.pullbackCongr_rfl
  simp only [chartLocalPullback, refineApp, refineChartIso_rfl, hid, hcongr, Iso.refl_hom,
    Iso.refl_inv]
  simp only [← compComparison_eq_pullbackComp_inv, pullbackComp_hom_app_eq_compCmp]
  exact transportCollapse
    (compComparison k a ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d))))
    ((pullbackFunctor (ringedSpaceHom k)).map ((compCmp a f (A.piece (i * d))).hom))
    ((pullbackFunctor (ringedSpaceHom k)).map (ψ.app i))
    ((pullbackFunctor (ringedSpaceHom k)).map (laurentPullbackCongrIso a L e i).inv)
    ((compCmp k a ((laurent L).piece i)).hom)
    ((pullbackFunctor (ringedSpaceHom k)).map
      ((compCmp a f (A.piece (i * d))).hom ≫ ψ.app i ≫ (laurentPullbackCongrIso a L e i).inv))
    (compCmp (k ≫ a) f (A.piece (i * d)))
    (compComparison k (a ≫ f) (A.piece (i * d)))
    (laurentPullback k L' i)
    ((laurentPullbackCongrIso (k ≫ a) L (compCongrIso a k L e) i).inv)
    ((ψ.pullback k).app i)
    (((pullbackFunctor (ringedSpaceHom k)).map_comp _ _).trans
      (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom k)).map
          ((compCmp a f (A.piece (i * d))).hom) ≫ z)
        ((pullbackFunctor (ringedSpaceHom k)).map_comp _ _)))
    (compCmp_inv_comp_compComparison_comp_map f a k (A.piece (i * d))) rfl
    (map_laurentPullbackCongrIso_inv_comp_compCmp a k L e i)

/-- If the isomorphisms `b^*L ≅ L₁` and `b^*L ≅ L₂` and the components with values in the powers of
`L₁` and `L₂` correspond under an isomorphism `L₁ ≅ L₂`, then they give the same morphisms. -/
theorem chartLocalPullback_eq_of_congrIso (f : T ⟶ S) (b : V'' ⟶ T)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L₁ L₂ : SheafOfModules.{u} (structureRingSheaf V''.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible V''.toRingedSpace.presheaf (isSheafStruct V'') L₁]
    [DCAG.SheafOfModules.IsInvertible V''.toRingedSpace.presheaf (isSheafStruct V'') L₂]
    (E₁ : (pullbackFunctor (ringedSpaceHom b)).obj L ≅ L₁)
    (E₂ : (pullbackFunctor (ringedSpaceHom b)).obj L ≅ L₂) (β : L₁ ≅ L₂)
    (hβ : E₁ ≪≫ β = E₂)
    (q₁ : ∀ j : ℤ, (pullbackFunctor (ringedSpaceHom (b ≫ f))).obj (A.piece (j * d)) ⟶
      (laurent L₁).piece j)
    (q₂ : ∀ j : ℤ, (pullbackFunctor (ringedSpaceHom (b ≫ f))).obj (A.piece (j * d)) ⟶
      (laurent L₂).piece j)
    (hq : ∀ j : ℤ, q₁ j ≫ (congrIso β j).hom = q₂ j) (i : ℤ) :
    chartLocalPullback f b A d L E₁ q₁ i = chartLocalPullback f b A d L E₂ q₂ i := by
  have hlpc : (laurentPullbackCongrIso b L E₁ i).hom ≫ (congrIso β i).hom =
      (laurentPullbackCongrIso b L E₂ i).hom := by
    rw [laurentPullbackCongrIso_hom, laurentPullbackCongrIso_hom, Category.assoc,
      congrIso_trans_hom, hβ]
  have hinv : (laurentPullbackCongrIso b L E₁ i).inv =
      (congrIso β i).hom ≫ (laurentPullbackCongrIso b L E₂ i).inv :=
    (Iso.eq_comp_inv _).mpr ((Iso.inv_comp_eq _).mpr hlpc.symm)
  exact congrArg (fun z ↦ (Scheme.Modules.pullbackComp b f).hom.app (A.piece (i * d)) ≫ z)
    ((congrArg (fun z ↦ q₁ i ≫ z) hinv).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun z ↦ z ≫ (laurentPullbackCongrIso b L E₂ i).inv) (hq i))))

/-- Let maps `ψ₁` and `ψ₂` be given on two opens of `T`. If the isomorphisms with the inverse images
of `L` and the maps correspond on a scheme `Z` with open immersions to both, then the morphisms that
they give agree on the sections over the opens in the image of `Z`. -/
theorem localApp_chartLocalApp_eq (f : T ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {Z₁ Z₂ Z : Scheme.{u}} (g₁ : Z₁ ⟶ T) [IsOpenImmersion g₁] (g₂ : Z₂ ⟶ T) [IsOpenImmersion g₂]
    {g : Z ⟶ T} [IsOpenImmersion g]
    (k₁ : Z ⟶ Z₁) [IsOpenImmersion k₁] (hk₁ : k₁ ≫ g₁ = g)
    (k₂ : Z ⟶ Z₂) [IsOpenImmersion k₂] (hk₂ : k₂ ≫ g₂ = g)
    (hb₁ : g ≫ f = k₁ ≫ g₁ ≫ f) (hb₂ : g ≫ f = k₂ ≫ g₂ ≫ f)
    {L₁ : SheafOfModules.{u} (structureRingSheaf Z₁.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible Z₁.toRingedSpace.presheaf (isSheafStruct Z₁) L₁]
    {L₂ : SheafOfModules.{u} (structureRingSheaf Z₂.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible Z₂.toRingedSpace.presheaf (isSheafStruct Z₂) L₂]
    (e₁ : (pullbackFunctor (ringedSpaceHom g₁)).obj L ≅ L₁)
    (e₂ : (pullbackFunctor (ringedSpaceHom g₂)).obj L ≅ L₂)
    (ψ₁ : Twisting (g₁ ≫ f) A d L₁) (ψ₂ : Twisting (g₂ ≫ f) A d L₂)
    (β : (pullbackFunctor (ringedSpaceHom k₁)).obj L₁ ≅
      (pullbackFunctor (ringedSpaceHom k₂)).obj L₂)
    (hE : refineChartIso g₁ k₁ hk₁ L e₁ ≪≫ β = refineChartIso g₂ k₂ hk₂ L e₂)
    (hq : ∀ j : ℤ, refineApp f g₁ k₁ hb₁ A d ψ₁ j ≫ (congrIso β j).hom =
      refineApp f g₂ k₂ hb₂ A d ψ₂ j)
    (i : ℤ) {W₁ : Z₁.Opens} {W₂ : Z₂.Opens} {W : Z.Opens} {V : T.Opens}
    (h₁ : g₁ ''ᵁ W₁ = V) (h₂ : g₂ ''ᵁ W₂ = V) (h : g ''ᵁ W = V) :
    ModuleHomGlue.localApp g₁ (chartLocalApp f g₁ A d L e₁ ψ₁.app i) h₁ =
      ModuleHomGlue.localApp g₂ (chartLocalApp f g₂ A d L e₂ ψ₂.app i) h₂ := by
  rw [chartLocalApp_eq_ofPullback_chartLocalPullback,
    chartLocalApp_eq_ofPullback_chartLocalPullback]
  refine ModuleHomGlue.localApp_ofPullback_eq_of_refinement g₁ g₂ k₁ hk₁ k₂ hk₂
    (chartLocalPullback f g₁ A d L e₁ ψ₁.app i) (chartLocalPullback f g₂ A d L e₂ ψ₂.app i)
    (chartLocalPullback f g A d L (refineChartIso g₁ k₁ hk₁ L e₁)
      (refineApp f g₁ k₁ hb₁ A d ψ₁) i)
    (transport_chartLocalPullback f g₁ k₁ hk₁ hb₁ A d L e₁ ψ₁ i) ?_ h₁ h₂ h
  refine Eq.trans (transport_chartLocalPullback f g₂ k₂ hk₂ hb₂ A d L e₂ ψ₂ i) ?_
  exact (chartLocalPullback_eq_of_congrIso f g A d L (refineChartIso g₁ k₁ hk₁ L e₁)
    (refineChartIso g₂ k₂ hk₂ L e₂) β hE (refineApp f g₁ k₁ hb₁ A d ψ₁)
    (refineApp f g₂ k₂ hb₂ A d ψ₂) hq i).symm

end Local

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
