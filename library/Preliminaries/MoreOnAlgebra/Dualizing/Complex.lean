/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Complex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.RingTheory.LocalProperties.Injective
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TensorComplex.TensorUnitIso
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology

/-!
# Dualizing complexes

A dualizing complex over a Noetherian commutative ring `A` is an object `K` of the derived category
of `A`-modules that has finite injective dimension and finite cohomology modules and for which the
homothety `A → RHom_A(K, K)` is a quasi-isomorphism. The third condition is a condition on the
bounded complexes `I` of injective modules that represent `K`: the chain map
`A[0] → Hom•_A(I, I)` is a quasi-isomorphism. The property is preserved by localization.

## Main definitions

* `Dualizing.homothety`: the homothety `A[0] → Hom•_A(I, I)` of a complex.
* `Dualizing.IsDerivedHomothetyQuasiIso`: `A → RHom_A(K, K)` is a quasi-isomorphism.
* `Dualizing.IsDualizingComplex`: the dualizing complexes.

## Main results

* `Dualizing.homComplex_represents_derivedHom`: the cohomology of `Hom•_A(I, I)`, for a bounded
  below complex `I` of injective modules, consists of the maps `I → I⟦n⟧` in the derived category.
* `Dualizing.quasiIso_homothety_of_rankOne`: the homothety is a quasi-isomorphism if the cohomology
  of `Hom•(J, J)` is isomorphic to `R` in degree zero and vanishes in the other degrees.
* `Dualizing.isDualizingComplex_localization`: localizations of dualizing complexes are dualizing.

## Implementation notes

The definitions hold for every model of the derived category. The localization theorem is stated for
the standard model `HasDerivedCategory.standard`, for which the derived extension of scalars is
defined.

## References

* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)
-/

@[expose] public section

namespace Dualizing

section Definition

open CategoryTheory

universe v u w

/-- The endomorphism complex of `I`, lifted to a universe containing both its groups of cochains and
the base ring. It is an abbreviation, since the lemmas on complexes apply to it. -/
noncomputable abbrev liftedEndomorphismComplex {A : Type u} [CommRing A]
    (I : CochainComplex (ModuleCat.{v} A) ℤ) : CochainComplex AddCommGrpCat.{max u v} ℤ :=
  ((AddCommGrpCat.uliftFunctor.{u, v}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (CochainComplex.HomComplex I I)

/-- The canonical scalar homothety chain map
`A[0] → Hom•_A(I, I)`, with both complexes universe-lifted. -/
@[implicit_reducible]
noncomputable def homothety {A : Type u} [CommRing A]
    (I : CochainComplex (ModuleCat.{v} A) ℤ) :
    (CochainComplex.singleFunctor AddCommGrpCat 0).obj
        (AddCommGrpCat.of (ULift.{v} A)) ⟶ liftedEndomorphismComplex I :=
  HomologicalComplex.mkHomFromSingle
    (AddCommGrpCat.ofHom
      { toFun := fun a ↦
          ULift.up (a.down • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I))
        map_zero' := by ext; simp
        map_add' := by intros; ext; simp [add_smul] })
    (fun k hk ↦ by
      obtain rfl : (1 : ℤ) = k := by simpa using hk
      ext a
      change ULift.up (CochainComplex.HomComplex.δ 0 1
        (a.down • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I))) = 0
      apply ULift.ext; simp)

/-- In degree zero the scalar homothety sends a scalar `a`, viewed in the single complex at
`ULift A` through the canonical identification of its degree-zero term, to the cochain
`a • 𝟙`. -/
theorem homothety_f_zero_apply_source {A : Type u} [CommRing A]
    (I : CochainComplex (ModuleCat.{v} A) ℤ)
    (a : ((CochainComplex.singleFunctor AddCommGrpCat 0).obj
      (AddCommGrpCat.of (ULift.{v} A))).X 0) :
    ((homothety I).f 0).hom a =
      ULift.up (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (AddCommGrpCat.of (ULift.{v} A))).hom.hom a).down •
          CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)) :=
  rfl

/-- If `I` is a bounded-below complex of injective modules, its Hom complex computes
derived Hom: degree-`n` cohomology classes are canonically the morphisms from `I` to
`I⟦n⟧` in the derived category. -/
theorem homComplex_represents_derivedHom {A : Type u} [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{v} A)]
    (I : CochainComplex (ModuleCat.{v} A) ℤ) (a n : ℤ) [I.IsStrictlyGE a]
    [∀ i, Injective (I.X i)] :
    Function.Bijective
      (fun (c : CochainComplex.HomComplex.CohomologyClass I I n) ↦
        DerivedCategory.Qh.map
          (CochainComplex.HomComplex.CohomologyClass.homAddEquiv c)) := by
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  exact (CochainComplex.IsKInjective.Qh_map_bijective _ _).comp
    (CochainComplex.HomComplex.CohomologyClass.homAddEquiv
      (K := I) (L := I) (n := n)).bijective

/-- The canonical map `A → RHom_A(K, K)` is a quasi-isomorphism.

This is the condition that `homothety I` is a quasi-isomorphism for every bounded complex `I` of
injective modules that represents `K`; the Hom complex of `I` computes the derived Hom. It is an
abbreviation, since it is used as a function of `I`. -/
abbrev IsDerivedHomothetyQuasiIso {A : Type u} [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{v} A)]
    (K : DerivedCategory (ModuleCat.{v} A)) : Prop :=
  ∀ (I : CochainComplex (ModuleCat.{v} A) ℤ), Nonempty (DerivedCategory.Q.obj I ≅ K) →
    (∀ i : ℤ, Injective (I.X i)) →
      (∃ a b : ℤ, I.IsStrictlyGE a ∧ I.IsStrictlyLE b) → QuasiIso (homothety I)

/-- A dualizing complex over a Noetherian commutative ring is a derived object of finite
injective dimension whose cohomology modules are finite and whose homothety map to its derived
endomorphism complex is a quasi-isomorphism. See also [SGA, 5 I 1.7]. -/
@[stacks 0A7B]
structure IsDualizingComplex {A : Type u} [CommRing A] [IsNoetherianRing A]
    [HasDerivedCategory.{w} (ModuleCat.{v} A)]
    (K : DerivedCategory (ModuleCat.{v} A)) : Prop where
  /-- The complex has finite injective dimension. -/
  finiteInjectiveDimension : DCAG.InjectiveDimension.HasFiniteInjectiveDimension K
  /-- Every cohomology module is finite over the base ring. -/
  finiteCohomology : ∀ i : ℤ,
    Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K)
  /-- Homothety from the base ring to the derived endomorphism complex is a
  quasi-isomorphism. -/
  homothetyQuasiIso : IsDerivedHomothetyQuasiIso K

end Definition

section Localization

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v w
universe uC vC uD vD

/-- An additive fully faithful functor identifies the cochains between two complexes with
the cochains between their images. -/
noncomputable def cochainAddEquivOfFullyFaithful
    {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
    [Preadditive C] [Preadditive D] (Φ : C ⥤ D) [Φ.Additive]
    [Φ.Full] [Φ.Faithful]
    (K L : CochainComplex C ℤ) (n : ℤ) :
    CochainComplex.HomComplex.Cochain K L n ≃+
      CochainComplex.HomComplex.Cochain
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n where
  toFun z := z.map Φ
  invFun z := CochainComplex.HomComplex.Cochain.mk
    (fun p q hpq ↦ Φ.preimage (z.v p q hpq))
  left_inv z := CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq ↦
    Φ.preimage_map (z.v p q hpq)
  right_inv z := CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq ↦
    Φ.map_preimage (z.v p q hpq)
  map_add' z z' := CochainComplex.HomComplex.Cochain.map_add z z' Φ

/-- The fully faithful universe lift identifies cochains linearly. -/
noncomputable def cochainULiftLinearEquiv
    {R : Type u} [CommRing R] (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    (n : ℤ) :
    ULift.{w, v} (CochainComplex.HomComplex.Cochain K L n) ≃ₗ[R]
      CochainComplex.HomComplex.Cochain
        (((ModuleCat.uliftFunctor.{w, v} R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.uliftFunctor.{w, v} R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) n := by
  let U := ModuleCat.uliftFunctor.{w, v} R
  let e := cochainAddEquivOfFullyFaithful U K L n
  let f : ULift.{w, v} (CochainComplex.HomComplex.Cochain K L n) →ₗ[R] _ := {
    toFun := fun z ↦ e z.down
    map_add' := by intro z z'; simp
    map_smul' r z := CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq ↦
      U.map_smul r (z.down.v p q hpq) }
  exact LinearEquiv.ofBijective f
    ⟨fun z z' h ↦ ULift.ext (e.injective h),
      fun z ↦ ⟨ULift.up (e.symm z), e.apply_symm_apply z⟩⟩

/-- Universe lifting commutes with the module-valued Hom complex. -/
noncomputable def homComplexULiftIso
    {R : Type u} [CommRing R] (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    (((ModuleCat.uliftFunctor.{w, v} R).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (CochainComplex.HomComplexR R K L)) ≅
      CochainComplex.HomComplexR R
        (((ModuleCat.uliftFunctor.{w, v} R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.uliftFunctor.{w, v} R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (cochainULiftLinearEquiv K L n).toModuleIso)

/-- Restriction along a ring equivalence commutes with the module-valued Hom complex. -/
noncomputable def homComplexRestrictScalarsIso
    {R : Type u} {S : Type w} [CommRing R] [CommRing S]
    (e : S ≃+* R) (I : CochainComplex (ModuleCat.{v} R) ℤ) :
    (((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (CochainComplex.HomComplexR R I I)) ≅
      CochainComplex.HomComplexR S
        (((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)
        (((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I) := by
  let F := ModuleCat.restrictScalars.{v} e.toRingHom
  apply HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ by
      let h := cochainAddEquivOfFullyFaithful F I I n
      let f : F.obj ((CochainComplex.HomComplexR R I I).X n) →ₗ[S] _ := {
        toFun := fun z ↦ h z
        map_add' := h.map_add
        map_smul' _ _ := CochainComplex.HomComplex.Cochain.ext _ _ fun _ _ _ ↦ rfl }
      exact (LinearEquiv.ofBijective f h.bijective).toModuleIso)

/-- Direct universe lifting agrees with two successive universe lifts. -/
noncomputable def uliftCompLinearEquiv
    {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    ULift.{max u w, v} M ≃ₗ[R] ULift.{w, max u v} (ULift.{u, v} M) where
  toFun x := ⟨⟨x.down⟩⟩
  invFun x := ⟨x.down.down⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x with | up x => cases x; rfl
  map_add' x y := rfl
  map_smul' r x := rfl

/-- Lifting a complex directly to the join of two universes agrees with lifting it twice. -/
noncomputable def uliftCompComplexIso
    {R : Type u} [CommRing R] (I : CochainComplex (ModuleCat.{v} R) ℤ) :
    (((ModuleCat.uliftFunctor.{max u w, v} R).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I) ≅
    (((ModuleCat.uliftFunctor.{w, max u v} R).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
      (((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I)) := by
  apply HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (uliftCompLinearEquiv (I.X i)).toModuleIso)

/-- Conjugation by a complex isomorphism identifies its endomorphism complexes. -/
noncomputable def homComplexCongrIso
    {R : Type u} [CommRing R] {I J : CochainComplex (ModuleCat.{v} R) ℤ}
    (e : I ≅ J) :
    CochainComplex.HomComplexR R I I ≅ CochainComplex.HomComplexR R J J := by
  let p : CochainComplex.HomComplexR R I I ≅ CochainComplex.HomComplexR R J I := {
    hom := DCAG.HomComplex.TensorHomMap.precomp R J I I e.inv
    inv := DCAG.HomComplex.TensorHomMap.precomp R I J I e.hom
    hom_inv_id := by simp [← DCAG.HomComplex.TensorHomMap.precomp_comp]
    inv_hom_id := by simp [← DCAG.HomComplex.TensorHomMap.precomp_comp] }
  let q : CochainComplex.HomComplexR R J I ≅ CochainComplex.HomComplexR R J J := {
    hom := DCAG.HomComplex.TensorHomMap.postcomp R J I J e.hom
    inv := DCAG.HomComplex.TensorHomMap.postcomp R J J I e.inv
    hom_inv_id := by simp [← DCAG.HomComplex.TensorHomMap.postcomp_comp]
    inv_hom_id := by simp [← DCAG.HomComplex.TensorHomMap.postcomp_comp] }
  exact p ≪≫ q

/-- A unital scalar action on a rank-one free endomorphism module is an isomorphism. -/
private theorem bijective_algebraMap_end_of_linearEquiv
    {R : Type u} [CommRing R] {C : Type uC} [Category.{vC} C]
    [Preadditive C] [Linear R C] (X : C)
    (e : R ≃ₗ[R] End X) : Function.Bijective (algebraMap R (End X)) := by
  by_cases h : Subsingleton R
  · have : Subsingleton (End X) := Equiv.subsingleton e.symm.toEquiv
    exact ⟨fun x y _ ↦ Subsingleton.elim x y, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · let : Nontrivial R := not_subsingleton_iff_nontrivial.mp h
    have : Module.Free R (End X) := Module.Free.of_equiv' inferInstance e
    have hrank : Module.finrank R (End X) = 1 :=
      (Module.nonempty_linearEquiv_iff_finrank_eq_one).mp ⟨e⟩
    exact Module.Free.bijective_algebraMap_of_finrank_eq_one hrank

/-- Zeroth Hom-complex homology identifies additively with derived endomorphisms. -/
noncomputable def homologyZeroEndAddEquiv
    {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{v} R) ℤ) [J.IsKInjective] :
    (CochainComplex.HomComplexR R J J).homology 0 ≃+
      End (DerivedCategory.Q.obj J) := by
  let V := forget₂ (ModuleCat.{v} R) AddCommGrpCat
  let H := CochainComplex.HomComplexR R J J
  let eV : (H.homology 0) ≃+ (J.HomComplex J).homology 0 :=
    ((H.sc 0).mapHomologyIso V).symm.addCommGroupIsoToAddEquiv
  let eH := (CochainComplex.HomComplex.homologyAddEquiv J J 0).trans
    (cohomologyClassRHomAddEquivOfIsKInjective J J 0)
  let q := HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)
  let eSrc : DerivedCategory.Qh.obj (q.obj J) ≅ DerivedCategory.Q.obj J :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)).app J
  let zJ : J ≅ J⟦(0 : ℤ)⟧ :=
    ((shiftFunctorZero (CochainComplex (ModuleCat.{v} R) ℤ) ℤ).app J).symm
  let eTgt : DerivedCategory.Qh.obj (q.obj (J⟦(0 : ℤ)⟧)) ≅
      DerivedCategory.Q.obj J :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)).app (J⟦(0 : ℤ)⟧) ≪≫
      DerivedCategory.Q.mapIso zJ.symm
  let f : (DerivedCategory.Qh.obj (q.obj J) ⟶
      DerivedCategory.Qh.obj (q.obj (J⟦(0 : ℤ)⟧))) →+
      (DerivedCategory.Q.obj J ⟶ DerivedCategory.Q.obj J) := {
    toFun := fun x ↦ eSrc.inv ≫ x ≫ eTgt.hom
    map_zero' := by simp
    map_add' := by intro x y; simp }
  let eEnd : (DerivedCategory.Qh.obj (q.obj J) ⟶
      DerivedCategory.Qh.obj (q.obj (J⟦(0 : ℤ)⟧))) ≃+
      End (DerivedCategory.Q.obj J) :=
    (AddEquiv.ofBijective f (Iso.homCongr eSrc eTgt).bijective).trans End.addEquiv.symm
  exact eV.trans (eH.trans eEnd)

/-- A cycle of the endomorphism complex, read as a cocycle of cochains. -/
private noncomputable def cyclesCocycle {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (z : (CochainComplex.HomComplexR R J J).cycles n) :
    CochainComplex.HomComplex.Cocycle J J n :=
  CochainComplex.HomComplex.Cocycle.mk
    (((CochainComplex.HomComplexR R J J).iCycles n).hom z) (n + 1) rfl
    (ConcreteCategory.congr_hom
      (HomologicalComplex.iCycles_d (CochainComplex.HomComplexR R J J) n (n + 1)) z)

/-- The comparison `V(H(S)) ≅ H(V(S))` is compatible with the projections from the cycles. -/
private theorem map_homologyπ_comp_mapHomologyIso_inv {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (S : ShortComplex C) [S.HasHomology] (V : C ⥤ D)
    [V.PreservesZeroMorphisms] [V.PreservesLeftHomologyOf S] [(S.map V).HasHomology] :
    V.map S.homologyπ ≫ (S.mapHomologyIso V).inv =
      (S.mapCyclesIso V).inv ≫ (S.map V).homologyπ := by
  let h := S.leftHomologyData
  have hπ : S.homologyπ ≫ h.homologyIso.hom = h.π := by
    rw [h.homologyπ_comp_homologyIso_hom, (cancel_mono h.i).mp
      (h.cyclesIso_hom_comp_i.trans (Category.id_comp h.i).symm)]
    exact Category.id_comp _
  have hV : V.map S.homologyπ ≫ V.map h.homologyIso.hom = (h.map V).π :=
    (V.map_comp _ _).symm.trans (congrArg V.map hπ)
  have hinv : (S.mapHomologyIso V).inv = V.map h.homologyIso.hom ≫ (h.map V).homologyIso.inv :=
    congrArg Iso.inv (h.mapHomologyIso_eq V)
  rw [hinv]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (h.map V).homologyIso.inv) hV).trans (h.map V).π_comp_homologyIso_inv)

/-- The class of a cycle of `Hom•(J, J)` is the class of the cocycle that it defines. -/
private theorem homologyAddEquiv_homologyπ {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (z : (CochainComplex.HomComplexR R J J).cycles n) :
    (CochainComplex.HomComplex.homologyAddEquiv J J n)
      (((((CochainComplex.HomComplexR R J J).sc n).mapHomologyIso
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat)).inv).hom
          (((CochainComplex.HomComplexR R J J).homologyπ n).hom z)) =
      CochainComplex.HomComplex.CohomologyClass.mk (cyclesCocycle J n z) := by
  let S := (CochainComplex.HomComplexR R J J).sc n
  let V := forget₂ (ModuleCat.{v} R) AddCommGrpCat
  let h := CochainComplex.HomComplex.leftHomologyData J J n
  refine (congrArg _ (ConcreteCategory.congr_hom
    (map_homologyπ_comp_mapHomologyIso_inv S V) z)).trans ?_
  refine (ConcreteCategory.congr_hom h.homologyπ_comp_homologyIso_hom
    ((S.mapCyclesIso V).inv.hom z)).trans (congrArg _ (Subtype.ext ?_))
  exact (ConcreteCategory.congr_hom h.cyclesIso_hom_comp_i ((S.mapCyclesIso V).inv.hom z)).trans
    (ConcreteCategory.congr_hom (S.leftHomologyData.map V).cyclesIso_inv_comp_iCycles z)

/-- A cocycle of degree zero, read as a map to `J⟦0⟧`, is the chain map that it defines. -/
private theorem equivHomShift_zero {R : Type u} [CommRing R]
    {J : CochainComplex (ModuleCat.{v} R) ℤ}
    (z : CochainComplex.HomComplex.Cocycle J J 0) :
    CochainComplex.HomComplex.Cocycle.equivHomShift.symm z ≫
      (shiftFunctorZero (CochainComplex (ModuleCat.{v} R) ℤ) ℤ).hom.app J = z.homOf := by
  ext i : 1
  simp [CochainComplex.HomComplex.Cocycle.equivHomShift_symm_apply,
    CochainComplex.HomComplex.Cocycle.homOf,
    CochainComplex.HomComplex.Cochain.rightShift_v,
    CochainComplex.shiftFunctorZero_hom_app_f]

/-- The class of a cycle of `Hom•(J, J)` goes to the endomorphism of `J` in the derived category
given by its chain map. -/
private theorem homologyZeroEndAddEquiv_π {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{v} R) ℤ) [J.IsKInjective]
    (z : (CochainComplex.HomComplexR R J J).cycles 0) :
    homologyZeroEndAddEquiv J (((CochainComplex.HomComplexR R J J).homologyπ 0).hom z) =
      End.of (DerivedCategory.Q.map (cyclesCocycle J 0 z).homOf) := by
  let η := DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)
  let V := forget₂ (ModuleCat.{v} R) AddCommGrpCat
  let H := CochainComplex.HomComplexR R J J
  change End.of ((η.app J).inv ≫ DerivedCategory.Qh.map
    (CochainComplex.HomComplex.CohomologyClass.toHom
      ((CochainComplex.HomComplex.homologyAddEquiv J J 0)
        (((H.sc 0).mapHomologyIso V).inv.hom ((H.homologyπ 0).hom z)))) ≫
    ((η.app (J⟦(0 : ℤ)⟧)).hom ≫ DerivedCategory.Q.map
      ((shiftFunctorZero (CochainComplex (ModuleCat.{v} R) ℤ) ℤ).hom.app J))) = _
  congr 1
  rw [homologyAddEquiv_homologyπ, CochainComplex.HomComplex.CohomologyClass.toHom_mk]
  have hnat := (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)).hom.naturality
    (CochainComplex.HomComplex.Cocycle.equivHomShift.symm (cyclesCocycle J 0 z))
  change DerivedCategory.Qh.map
      ((HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)).map
        (CochainComplex.HomComplex.Cocycle.equivHomShift.symm (cyclesCocycle J 0 z))) ≫
      (η.app _).hom = (η.app J).hom ≫ DerivedCategory.Q.map _ at hnat
  rw [← Category.assoc (DerivedCategory.Qh.map _) (η.app _).hom, hnat]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
    equivHomShift_zero]

/-- Zeroth Hom-complex homology identifies `R`-linearly with derived endomorphisms. -/
noncomputable def homologyZeroEndLinearEquiv {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{v} R) ℤ) [J.IsKInjective] :
    (CochainComplex.HomComplexR R J J).homology 0 ≃ₗ[R]
      End (DerivedCategory.Q.obj J) :=
  { homologyZeroEndAddEquiv J with
    map_smul' := by
      intro r x
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
        ((CochainComplex.HomComplexR R J J).homologyπ 0)).mp inferInstance x
      change homologyZeroEndAddEquiv J (r • _) = r • homologyZeroEndAddEquiv J _
      rw [← map_smul, homologyZeroEndAddEquiv_π, homologyZeroEndAddEquiv_π]
      change End.of (DerivedCategory.Q.map (cyclesCocycle J 0 (r • z)).homOf) = _
      have heq : (cyclesCocycle J 0 (r • z)).homOf =
          r • (cyclesCocycle J 0 z).homOf := by
        ext i : 1
        change (((CochainComplex.HomComplexR R J J).iCycles 0).hom (r • z)).v i i _ =
          r • (((CochainComplex.HomComplexR R J J).iCycles 0).hom z).v i i _
        exact congrArg (fun c ↦ c.v i i (add_zero i))
          (map_smul ((CochainComplex.HomComplexR R J J).iCycles 0).hom r z)
      rw [heq, Functor.map_smul]
      rfl }

/-- The scalar homothety before forgetting the module structure. -/
noncomputable def moduleScalarHomothety {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    (CochainComplex.singleFunctor (ModuleCat.{max u v} R) 0).obj
      (ModuleCat.of R (ULift.{max u v} R)) ⟶ CochainComplex.HomComplexR R J J :=
  HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom ((LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
      (CochainComplex.HomComplex.Cochain.ofHom (𝟙 J))).comp
        (ULift.moduleEquiv (R := R)).toLinearMap)) (by
      intro k hk
      obtain rfl : (1 : ℤ) = k := by simpa using hk
      ext x
      change CochainComplex.HomComplex.δ 0 1
        (x.down • CochainComplex.HomComplex.Cochain.ofHom (𝟙 J)) = 0
      simp)

/-- A map from a single complex to `K` is determined on cycles by its value in the degree of the
single object. -/
private theorem singleObjCyclesSelfIso_inv_comp_cyclesMap_iCycles {C : Type*} [Category* C]
    [Preadditive C] [HasZeroObject C] [CategoryWithHomology C] {M : C} {K : CochainComplex C ℤ}
    {i : ℤ} (φ : M ⟶ K.X i) (hφ : ∀ j, (ComplexShape.up ℤ).Rel i j → φ ≫ K.d i j = 0) :
    (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) i M).inv ≫
      HomologicalComplex.cyclesMap (HomologicalComplex.mkHomFromSingle φ hφ) i ≫ K.iCycles i =
        φ := by
  simp

/-- A map from a single complex to `K` is given on homology by its value on cycles. -/
private theorem singleObjHomologySelfIso_inv_comp_homologyMap {C : Type*} [Category* C]
    [Preadditive C] [HasZeroObject C] [CategoryWithHomology C] {M : C} {K : CochainComplex C ℤ}
    {i : ℤ} (f : (HomologicalComplex.single C (ComplexShape.up ℤ) i).obj M ⟶ K) :
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) i M).inv ≫
      HomologicalComplex.homologyMap f i =
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) i M).inv ≫
          HomologicalComplex.cyclesMap f i ≫ K.homologyπ i := by
  rw [← HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ_assoc]

/-- The scalar homothety sends a scalar to the class of its multiplication on `J`. -/
private theorem moduleScalarHomothety_homology_zero {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{max u v} R) ℤ) [J.IsKInjective]
    (x : ULift.{max u v} R) :
    homologyZeroEndLinearEquiv J
      ((HomologicalComplex.homologyMap (moduleScalarHomothety J) 0).hom
        ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
          (ModuleCat.of R (ULift.{max u v} R))).inv.hom x)) =
      algebraMap R (End (DerivedCategory.Q.obj J)) x.down := by
  let M := ModuleCat.of R (ULift.{max u v} R)
  let z := (HomologicalComplex.cyclesMap (moduleScalarHomothety J) 0).hom
    ((HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 M).inv.hom x)
  have hz : cyclesCocycle J 0 z = CochainComplex.HomComplex.Cocycle.ofHom (x.down • 𝟙 J) := by
    have hi : ((CochainComplex.HomComplexR R J J).iCycles 0).hom z =
        x.down • CochainComplex.HomComplex.Cochain.ofHom (𝟙 J) :=
      ConcreteCategory.congr_hom (singleObjCyclesSelfIso_inv_comp_cyclesMap_iCycles (M := M)
        (K := CochainComplex.HomComplexR R J J) (i := 0) _ _) x
    refine Subtype.ext (hi.trans ?_)
    refine CochainComplex.HomComplex.Cochain.ext _ _ fun i j hij ↦ ?_
    obtain rfl : j = i := by lia
    rfl
  have hmap : (HomologicalComplex.homologyMap (moduleScalarHomothety J) 0).hom
      ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).inv.hom x) =
        ((CochainComplex.HomComplexR R J J).homologyπ 0).hom z :=
    ConcreteCategory.congr_hom
      (singleObjHomologySelfIso_inv_comp_homologyMap (moduleScalarHomothety J)) x
  change homologyZeroEndAddEquiv J _ = _
  rw [hmap, homologyZeroEndAddEquiv_π, hz,
    CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self, Functor.map_smul,
    CategoryTheory.Functor.map_id]
  rfl

/-- Rank one of derived endomorphisms makes the canonical scalar homothety invertible. -/
private theorem isIso_homologyMap_moduleScalarHomothety {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{max u v} R) ℤ) [J.IsKInjective]
    (e : (CochainComplex.HomComplexR R J J).homology 0 ≃ₗ[R] R) :
    IsIso (HomologicalComplex.homologyMap (moduleScalarHomothety J) 0) := by
  let eEnd := homologyZeroEndLinearEquiv J
  let eS := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
    (ModuleCat.of R (ULift.{max u v} R))
  let f := HomologicalComplex.homologyMap (moduleScalarHomothety J) 0
  have hAlg := bijective_algebraMap_end_of_linearEquiv (DerivedCategory.Q.obj J)
    (e.symm.trans eEnd)
  have hc : Function.Bijective
      ((eEnd : _ → _) ∘ f.hom ∘ eS.inv.hom) := by
    have heq : ((eEnd : _ → _) ∘ f.hom ∘ eS.inv.hom) =
        (algebraMap R (End (DerivedCategory.Q.obj J))) ∘
          (ULift.moduleEquiv (R := R) (M := R) : ULift.{max u v} R → R) := by
      funext x
      exact moduleScalarHomothety_homology_zero J x
    rw [heq]
    exact hAlg.comp (ULift.moduleEquiv (R := R) (M := R)).bijective
  have hc' : Function.Bijective (f.hom ∘ eS.inv.hom) :=
    hc.of_comp_left eEnd.injective
  exact (ConcreteCategory.isIso_iff_bijective f).2
    ((Function.Bijective.of_comp_iff f.hom eS.toLinearEquiv.symm.bijective).1 hc')

/-- The additive homothety `A[0] ⟶ Hom^•(J, J)` of `Dualizing.homothety` and the `R`-linear
`Dualizing.moduleScalarHomothety` differ only by the isomorphisms comparing the forgetful image of
`Hom^•_R(J, J)` with its universe lift, so one is a quasi-isomorphism exactly when the other is. -/
theorem quasiIso_homothety_iff_moduleScalarHomothety {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    QuasiIso (homothety J) ↔ QuasiIso (moduleScalarHomothety J) := by
  let V := forget₂ (ModuleCat.{max u v} R) AddCommGrpCat
  let H := CochainComplex.HomComplexR R J J
  let eLift : (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj H ≅
      liftedEndomorphismComplex J :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ (AddEquiv.ulift.symm :
        CochainComplex.HomComplex.Cochain J J n ≃+
          ULift.{u} (CochainComplex.HomComplex.Cochain J J n)).toAddCommGrpIso)
  let eS := (Functor.mapCochainComplexSingleFunctor V 0).app
    (ModuleCat.of R (ULift.{max u v} R))
  have hEq : eS.inv ≫
      (V.mapHomologicalComplex (ComplexShape.up ℤ)).map (moduleScalarHomothety J) ≫
        eLift.hom = homothety J := by
    apply HomologicalComplex.from_single_hom_ext
    ext x
    rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmap : (V.mapHomologicalComplex (ComplexShape.up ℤ)).map (moduleScalarHomothety J) =
        eS.hom ≫ homothety J ≫ eLift.inv := by
      rw [← hEq]
      simp
    have : QuasiIso ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (moduleScalarHomothety J)) := by
      rw [hmap]
      infer_instance
    exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
      (moduleScalarHomothety J) V).1 this
  · rw [← hEq]
    infer_instance

/-- A rank-one zeroth endomorphism module and vanishing in the other degrees imply
that the canonical homothety is a quasi-isomorphism. -/
theorem quasiIso_homothety_of_rankOne {R : Type u} [CommRing R]
    (J : CochainComplex (ModuleCat.{max u v} R) ℤ) [J.IsKInjective]
    (e : (CochainComplex.HomComplexR R J J).homology 0 ≃ₗ[R] R)
    (hz : ∀ n : ℤ, n ≠ 0 → IsZero ((CochainComplex.HomComplexR R J J).homology n)) :
    QuasiIso (homothety J) := by
  refine (quasiIso_homothety_iff_moduleScalarHomothety J).2 ?_
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hn : n = 0
  · subst n
    exact isIso_homologyMap_moduleScalarHomothety J e
  · exact IsZero.isIso
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0
        (ModuleCat.of R (ULift.{max u v} R)) n hn) (hz n hn) _

/-- A functor preserving zero morphisms preserves strict lower bounds of complexes. -/
private theorem isStrictlyGE_map_obj {R : Type*} {S : Type*} [Category R] [Category S]
    [HasZeroMorphisms R] [HasZeroMorphisms S] (F : R ⥤ S) [F.PreservesZeroMorphisms]
    (K : CochainComplex R ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a := by
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi ↦ F.map_isZero ((CochainComplex.isStrictlyGE_iff K a).mp ‹_› i hi)

/-- A bounded-below injective representative computes mixed-universe derived internal Hom. -/
noncomputable def derivedInternalHomModelIso
    {R : Type u} [CommRing R]
    (I : CochainComplex (ModuleCat.{max u v} R) ℤ) (a : ℤ)
    (hGE : I.IsStrictlyGE a) (hInj : ∀ i, Injective (I.X i)) :
    (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max u v} R).obj
        (Opposite.op (DerivedCategory.Q.obj I), DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (CochainComplex.HomComplexR R I I) := by
  let S := ULift.{max u v} R
  let e : S ≃+* R := ULift.ringEquiv
  let F := ModuleCat.restrictScalars.{max u v} e.toRingHom
  let G := ModuleCat.restrictScalars.{max u v} e.symm.toRingHom
  let E := DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{u, max u v} R
  let J : CochainComplex (ModuleCat.{max u v} S) ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have : J.IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact Functor.map_isZero F ((CochainComplex.isStrictlyGE_iff I a).mp hGE i hi)
  have : ∀ i, Injective (J.X i) := by
    intro i
    change Injective (F.obj (I.X i))
    have : Injective (I.X i) := hInj i
    infer_instance
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J a
  let eJ : E.functor.obj (DerivedCategory.Q.obj I) ≅ DerivedCategory.Q.obj J :=
    F.mapDerivedCategoryFactors.app I
  let eH := DCAG.DerivedHom.BaseChange.homModelIso J J eJ eJ
  let eG := G.mapDerivedCategoryFactors.app (CochainComplex.HomComplexR S J J)
  let eC := homComplexRestrictScalarsIso e.symm J
  let eM := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let eI : I ≅ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj J :=
    eM.unitIso.app I
  exact E.inverse.mapIso eH ≪≫ eG ≪≫
    DerivedCategory.Q.mapIso eC ≪≫
    DerivedCategory.Q.mapIso (homComplexCongrIso eI.symm)

/-- The additive homothety, viewed as a morphism of modules after lifting its
endomorphism complex to the common scalar/module universe. -/
noncomputable def liftedModuleHomothety {R : Type u} [CommRing R]
    (I : CochainComplex (ModuleCat.{v} R) ℤ) :
    (CochainComplex.singleFunctor (ModuleCat.{max u v} R) 0).obj
        (ModuleCat.of R (ULift.{v} R)) ⟶
      ((ModuleCat.uliftFunctor.{u} R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.HomComplexR R I I) := by
  let smul : R →ₗ[R] CochainComplex.HomComplex.Cochain I I 0 :=
    LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
      (CochainComplex.HomComplex.Cochain.ofHom (𝟙 I))
  let f : ULift.{v} R →ₗ[R]
      (((ModuleCat.uliftFunctor.{u} R).obj
        ((CochainComplex.HomComplexR R I I).X 0)) : Type max u v) :=
    (ULift.moduleEquiv.{u, v, u} (R := R)
      (M := CochainComplex.HomComplex.Cochain I I 0)).symm.toLinearMap.comp
      (smul.comp (ULift.moduleEquiv.{u, u, v} (R := R) (M := R)).toLinearMap)
  exact HomologicalComplex.mkHomFromSingle (ModuleCat.ofHom f) (by
    intro k hk
    have hk' : (1 : ℤ) = k := by simpa using hk
    subst k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ULift.up (CochainComplex.HomComplex.δ 0 1
      (a.down • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I))) = 0
    apply ULift.ext
    simp)

/-- Forgetting the module structure turns the module-valued homothety back into the additive
homothety, up to the comparison of the two single-object complexes. -/
private theorem liftedModuleHomothety_forget {R : Type u} [CommRing R]
    (I : CochainComplex (ModuleCat.{v} R) ℤ) :
    let V := forget₂ (ModuleCat.{max u v} R) AddCommGrpCat
    let g := (V.mapHomologicalComplex (ComplexShape.up ℤ)).map (liftedModuleHomothety I)
    let e := (Functor.mapCochainComplexSingleFunctor V 0).app
      (ModuleCat.of R (ULift.{v} R))
    e.inv ≫ g = homothety I := by
  dsimp only
  apply HomologicalComplex.from_single_hom_ext
  ext a
  rfl

/-- The module-valued homothety is a quasi-isomorphism as soon as the additive one is. -/
theorem quasiIso_liftedModuleHomothety {R : Type u} [CommRing R]
    (I : CochainComplex (ModuleCat.{v} R) ℤ)
    (hI : QuasiIso (homothety I)) : QuasiIso (liftedModuleHomothety I) := by
  let V := forget₂ (ModuleCat.{max u v} R) AddCommGrpCat
  let g := (V.mapHomologicalComplex (ComplexShape.up ℤ)).map (liftedModuleHomothety I)
  let e := (Functor.mapCochainComplexSingleFunctor V 0).app
    (ModuleCat.of R (ULift.{v} R))
  have hcomp : QuasiIso (e.inv ≫ g) := by
    rw [liftedModuleHomothety_forget]
    exact hI
  have hg : QuasiIso g := quasiIso_of_comp_left e.inv g
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (liftedModuleHomothety I) V).1 hg

/-- The scalar homothety map into the Hom complex of the universe-lifted representative. -/
noncomputable def firstLiftHomothety {R : Type u} [CommRing R]
    (I : CochainComplex (ModuleCat.{v} R) ℤ) :
    (CochainComplex.singleFunctor (ModuleCat.{max u v} R) 0).obj
        (ModuleCat.of R (ULift.{v} R)) ⟶
      CochainComplex.HomComplexR R
        (((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)
        (((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I) :=
  liftedModuleHomothety I ≫ (homComplexULiftIso.{u, v, u} I I).hom

/-- If the homothety of `I` is a quasi-isomorphism, then so is `firstLiftHomothety I`. -/
private theorem firstLiftHomothety_quasiIso {R : Type u} [CommRing R]
    (I : CochainComplex (ModuleCat.{v} R) ℤ)
    (hI : QuasiIso (homothety I)) :
    QuasiIso (firstLiftHomothety I) := by
  have : QuasiIso (liftedModuleHomothety I) := quasiIso_liftedModuleHomothety I hI
  exact inferInstanceAs
    (QuasiIso (liftedModuleHomothety I ≫ (homComplexULiftIso.{u, v, u} I I).hom))

/-- If the homothety of `I` is a quasi-isomorphism, then so is its image under a second universe
lift. -/
private theorem secondLiftHomothety_quasiIso {R : Type u} [CommRing R]
    (I : CochainComplex (ModuleCat.{v} R) ℤ)
    (hI : QuasiIso (homothety I)) :
    let I₁ := ((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I
    let U₂ := ModuleCat.uliftFunctor.{w, max u v} R
    QuasiIso (((U₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (firstLiftHomothety I)) ≫ (homComplexULiftIso.{u, max u v, w} I₁ I₁).hom) := by
  dsimp only
  let U₂ := ModuleCat.uliftFunctor.{w, max u v} R
  have hmap : QuasiIso ((U₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (firstLiftHomothety I)) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
      (firstLiftHomothety I) U₂).2 (firstLiftHomothety_quasiIso I hI)
  infer_instance

/-- The source homothety, transported into the module universe used by base change. -/
noncomputable def sourceHomothetyAtCommonUniverse {R : Type u} [CommRing R]
    (I : CochainComplex (ModuleCat.{v} R) ℤ) :
    let Iu := ((ModuleCat.uliftFunctor.{max u w, v} R).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I
    let U₂ := ModuleCat.uliftFunctor.{w, max u v} R
    (U₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor (ModuleCat.{max u v} R) 0).obj
          (ModuleCat.of R (ULift.{v} R))) ⟶
      CochainComplex.HomComplexR R Iu Iu := by
  dsimp only
  let I₁ := ((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  let U₂ := ModuleCat.uliftFunctor.{w, max u v} R
  exact (U₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (firstLiftHomothety I) ≫
    (homComplexULiftIso.{u, max u v, w} I₁ I₁).hom ≫
    (homComplexCongrIso (uliftCompComplexIso.{u, v, w} I).symm).hom

/-- The transported source homothety is a quasi-isomorphism as soon as the additive homothety
of the representative is. -/
theorem sourceHomothetyAtCommonUniverse_quasiIso {R : Type u} [CommRing R]
    (I : CochainComplex (ModuleCat.{v} R) ℤ)
    (hI : QuasiIso (homothety I)) :
    QuasiIso (sourceHomothetyAtCommonUniverse.{u, v, w} I) := by
  dsimp only [sourceHomothetyAtCommonUniverse, id_eq]
  let : QuasiIso (((ModuleCat.uliftFunctor.{w, max u v} R).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (firstLiftHomothety I) ≫
      (homComplexULiftIso.{u, max u v, w}
        (((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)
        (((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)).hom) :=
    secondLiftHomothety_quasiIso I hI
  rw [← Category.assoc]
  infer_instance

/-- The base ring of a dualizing complex is small relative to the module universe. -/
theorem small_base_from_dualizing {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A))
    (hK : IsDualizingComplex K) : Small.{v} A := by
  obtain ⟨a, b, hAmp⟩ := hK.finiteInjectiveDimension
  obtain ⟨I, hGE, hLE, hIinj, hIrep⟩ := hAmp
  obtain ⟨e⟩ := hIrep
  have hQI := hK.homothetyQuasiIso I ⟨e.symm⟩ hIinj ⟨a, b, hGE, hLE⟩
  have : IsIso (HomologicalComplex.homologyMap (homothety I) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap (homothety I) 0).mp (hQI.quasiIsoAt 0)
  let F := AddCommGrpCat.uliftFunctor.{u, v}
  let H := CochainComplex.HomComplex I I
  let g : AddCommGrpCat.of (ULift.{v} A) ⟶ F.obj (H.homology 0) :=
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).inv ≫
      HomologicalComplex.homologyMap (homothety I) 0 ≫ ((H.sc 0).mapHomologyIso F).hom
  have : IsIso g := IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ‹_› (Iso.isIso_hom _))
  have hg : Function.Injective g.hom :=
    ((ConcreteCategory.isIso_iff_bijective g).mp inferInstance).1
  have : Small.{v} (F.obj (H.homology 0)) :=
    small_of_surjective (f := fun x : H.homology 0 ↦ ULift.up x) ULift.up_surjective
  exact small_of_injective (f := fun x : A ↦ g.hom ⟨x⟩) fun _ _ h ↦ congrArg ULift.down (hg h)

/-- Let `B` be a localization of the Noetherian ring `A`. The base change to `B` of an injective
`A`-module is injective, also after a lift of the universe. -/
private theorem localized_extension_injective {A : Type u} {B : Type w}
    [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    (S : Submonoid A) [IsLocalization S B] [Small.{v} A]
    (M : ModuleCat.{v} A) [Injective M] :
    Injective ((ModuleCat.extendScalars (algebraMap A B)).obj
      ((ModuleCat.uliftFunctor.{max u w} A).obj M)) := by
  let U := ModuleCat.uliftFunctor.{max u w} A
  let F := ModuleCat.extendScalars.{u, w, max v u w} (algebraMap A B)
  let T := TensorProduct A B (M : Type v)
  have hT : Module.Injective B T := by
    have : Module.Injective A (M : Type v) :=
      (Module.injective_iff_injective_object A M).mpr inferInstance
    let f : M →ₗ[A] TensorProduct A B (M : Type v) := TensorProduct.mk A B M 1
    have : IsLocalizedModule S f :=
      IsLocalization.tensorProduct_isLocalizedModule (S := S) (A := B) (M := M)
    exact Module.injective_of_isLocalizedModule S f
  let : Small.{max u w v} B := inferInstance
  have hLift : Module.Injective B (ULift.{max u w, max w v} T) :=
    Module.ulift_injective_of_injective.{w, max w v, max u w} B hT
  let B_A := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  let : IsScalarTower A B B_A :=
    IsScalarTower.of_algebraMap_smul (by intro r x; rfl)
  let eB : B ≃ₗ[B] B_A := LinearEquiv.refl B B
  let eM : (M : Type v) ≃ₗ[A] ULift.{max u w, v} (M : Type v) :=
    (ULift.moduleEquiv (R := A)).symm
  let e := (ULift.moduleEquiv (R := B)).trans
    (TensorProduct.AlgebraTensorModule.congr eB eM)
  let pageXIso : ModuleCat.of B (ULift.{max u w, max w v} T) ≅
      F.obj (U.obj M) := by
    change ModuleCat.of B (ULift.{max u w, max w v} T) ≅
      ModuleCat.of B (TensorProduct A B_A (ULift.{max u w, v} (M : Type v)))
    exact e.toModuleIso
  let : Injective (ModuleCat.of B (ULift.{max u w, max w v} T)) :=
    (Module.injective_iff_injective_object B (ULift.{max u w, max w v} T)).mp hLift
  exact Injective.of_iso pageXIso inferInstance

/-- The cohomology modules of the universe lift of a dualizing complex are finite. -/
private theorem finite_homology_lift {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) (i : ℤ) :
    Module.Finite A ((DerivedCategory.homologyFunctor
      (ModuleCat.{max (max u v) w} A) i).obj
      ((ModuleCat.uliftFunctor.{max u w} A).mapDerivedCategory.obj K)) := by
  let U := ModuleCat.uliftFunctor.{max u w} A
  have eU := (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso U i).app K
  let : Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K) :=
    hK.finiteCohomology i
  have hfinite : Module.Finite A
      (U.obj ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K)) :=
    Module.Finite.equiv ULift.moduleEquiv.symm
  let : Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i ⋙ U).obj K) := by
    simpa only [Functor.comp_obj] using hfinite
  exact Module.Finite.equiv eU.toLinearEquiv.symm

/-- The universe lift of a dualizing complex is pseudo-coherent. -/
private theorem lifted_pseudoCoherent {A : Type u} {B : Type w} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (K : DerivedCategory (ModuleCat.{v} A))
    (hK : IsDualizingComplex K) :
    DCAG.PseudoCoherence.IsPseudoCoherent
      ((ModuleCat.uliftFunctor.{max u w} A).mapDerivedCategory.obj K) := by
  let U := ModuleCat.uliftFunctor.{max u w} A
  let KU := U.mapDerivedCategory.obj K
  obtain ⟨a, b, hAmp⟩ := hK.finiteInjectiveDimension
  obtain ⟨I, hGE, hLE, hIinj, ⟨e⟩⟩ := hAmp
  have hbound : ∃ b : ℤ, ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K) := by
    refine ⟨b, ?_⟩
    intro i hi
    have hz := DerivedCategory.isZero_of_isLE (DerivedCategory.Q.obj I) b i hi
    exact hz.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).mapIso e)
  have hboundU : ∃ b : ℤ, ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{max (max u v) w} A) i).obj KU) := by
    obtain ⟨b, hb⟩ := hbound
    refine ⟨b, ?_⟩
    intro i hi
    have hz := hb i hi
    have eU := (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso U i).app K
    exact (Functor.map_isZero U hz).of_iso eU
  exact (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    KU 0 (ULift.{max (max u v) w} A)).2.1.mpr ⟨hboundU, finite_homology_lift K hK⟩

/-- The cohomology modules of the localization of a dualizing complex are finite. -/
private theorem finiteCohomology_localization {A : Type u} {B : Type w}
    [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    (S : Submonoid A) [IsLocalization S B]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    ∀ i : ℤ, Module.Finite B ((DerivedCategory.homologyFunctor
      (ModuleCat.{max (max u v) w} B) i).obj
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, w, v}
        (algebraMap A B)).functor.obj
        ((ModuleCat.uliftFunctor.{max u w} A).mapDerivedCategory.obj K))) := by
  intro i
  let U := ModuleCat.uliftFunctor.{max u w} A
  let KU := U.mapDerivedCategory.obj K
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, w, v}
    (algebraMap A B)
  have hf : (algebraMap A B).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S)
  have eH := (CochainComplex.DerivedTensor.derivedExtensionScalarsHomologyIso.{u, w, v}
    (algebraMap A B) hf i).app KU
  let M := ((DerivedCategory.homologyFunctor (ModuleCat.{max (max u v) w} A) i).obj KU)
  let : Algebra A B := (algebraMap A B).toAlgebra
  let : Module.Finite A M := finite_homology_lift K hK i
  have hExt : Module.Finite B ((ModuleCat.extendScalars (algebraMap A B)).obj
      (ModuleCat.of A M)) := by
    change Module.Finite B (TensorProduct A B M)
    exact Module.Finite.base_change A B M
  let : Module.Finite B
      ((DerivedCategory.homologyFunctor (ModuleCat.{max (max u v) w} A) i ⋙
        ModuleCat.extendScalars (algebraMap A B)).obj KU) := by
    simpa only [Functor.comp_obj, M] using hExt
  exact Module.Finite.equiv eH.toLinearEquiv.symm

/-- The derived extension of scalars along a localization is computed by the extension of scalars of
any complex. -/
private theorem localized_extension_model {A : Type u} {B : Type w}
    [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    (S : Submonoid A) [IsLocalization S B]
    (J : CochainComplex (ModuleCat.{max v u w} A) ℤ) :
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, w, v}
      (algebraMap A B)).comparison.app J) := by
  let hf : (algebraMap A B).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S)
  let : Algebra A B := (algebraMap A B).toAlgebra
  let F := CochainComplex.DerivedTensor.extensionScalars.{u, w, v} (algebraMap A B)
  have : F.PreservesHomology :=
    CochainComplex.DerivedTensor.extensionScalars_preservesHomology.{u, w, v}
      (algebraMap A B) hf
  have : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, w, v}
    (algebraMap A B)
  have : IsIso D.comparison := by
    apply Functor.isIso_of_isLeftDerivedFunctor_of_inverts D.functor D.comparison
      (W := HomologicalComplex.quasiIso (ModuleCat.{max v u w} A) (ComplexShape.up ℤ))
    intro X Y g hg
    have : QuasiIso g := hg
    change IsIso (DerivedCategory.Q.map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g))
    infer_instance
  infer_instance

/-- Extension of scalars along `A → B` carries the universe-lifted scalar module `A` to `B`. -/
noncomputable def localizedBaseModuleEquiv {A : Type u} {B : Type w}
    [CommRing A] [CommRing B] [Algebra A B] :
    ((ModuleCat.extendScalars.{u, w, max v u w} (algebraMap A B)).obj
      ((ModuleCat.uliftFunctor.{w, max u v} A).obj
        (ModuleCat.of A (ULift.{v} A)))) ≃ₗ[B] B := by
  let B_A := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  letI : IsScalarTower A B B_A :=
    IsScalarTower.of_algebraMap_smul (by intro r x; rfl)
  let eB : B_A ≃ₗ[B] B := {
    toFun := fun x ↦ x
    invFun := fun x ↦ x
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := by intro a x; rfl }
  let eM : ULift.{w, max u v} (ULift.{v} A) ≃ₗ[A] A :=
    (ULift.moduleEquiv (R := A)).trans (ULift.moduleEquiv (R := A))
  change TensorProduct A B_A (ULift.{w, max u v} (ULift.{v} A)) ≃ₗ[B] B
  exact (TensorProduct.AlgebraTensorModule.congr eB eM).trans
    (TensorProduct.AlgebraTensorModule.rid A B B)

/-- If `RHom_B(L, L)` is a module isomorphic to `B` in degree zero, then the homothety `B →
RHom_B(L, L)` is a quasi-isomorphism. -/
private theorem isDerivedHomothetyQuasiIso_of_iso_single {B : Type u} [CommRing B]
    {L : DerivedCategory (ModuleCat.{max u v} B)} (M : ModuleCat.{max u v} B) (eM : M ≃ₗ[B] B)
    (e : (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max u v} B).obj (Opposite.op L, L) ≅
      DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor (ModuleCat.{max u v} B) 0).obj M)) :
    IsDerivedHomothetyQuasiIso L := by
  rintro J ⟨eJ⟩ hJ ⟨c, d, hGE, _⟩
  let H := CochainComplex.HomComplexR B J J
  let eH : DerivedCategory.Q.obj H ≅ DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{max u v} B) 0).obj M) :=
    (derivedInternalHomModelIso.{u, v} J c hGE hJ).symm ≪≫
      (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max u v} B).mapIso
        (eJ.symm.op.prod eJ) ≪≫ e
  let eHn (n : ℤ) : H.homology n ≅
      ((CochainComplex.singleFunctor (ModuleCat.{max u v} B) 0).obj M).homology n :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v} B) n).app H).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{max u v} B) n).mapIso eH ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v} B) n).app _
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J c
  exact quasiIso_homothety_of_rankOne J
    ((eHn 0 ≪≫ HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M
      ).toLinearEquiv.trans eM)
    fun n hn ↦ (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 M n hn).of_iso
      (eHn n)

/-- If `K` is a dualizing complex over `A`, then `RHom_A(K, K)` is `A` in degree zero. -/
private theorem nonempty_derivedHom_self_iso {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    letI KU := (ModuleCat.uliftFunctor.{max u w} A).mapDerivedCategory.obj K
    letI R := ((ModuleCat.uliftFunctor.{w, max u v} A).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor (ModuleCat.{max u v} A) 0).obj (.of A (ULift.{v} A)))
    Nonempty ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max v u w} A).obj
      (Opposite.op KU, KU) ≅ DerivedCategory.Q.obj R) := by
  let U := ModuleCat.uliftFunctor.{max u w} A
  obtain ⟨a, b, I, hGE, hLE, hI, ⟨eI⟩⟩ := hK.finiteInjectiveDimension
  let Iu : CochainComplex (ModuleCat.{max v u w} A) ℤ :=
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let eK : U.mapDerivedCategory.obj K ≅ DerivedCategory.Q.obj Iu :=
    U.mapDerivedCategory.mapIso eI ≪≫ U.mapDerivedCategoryFactors.app I
  have := small_base_from_dualizing K hK
  have hIu (i : ℤ) : Injective (Iu.X i) := by
    have := hI i
    change Injective (U.obj (I.X i))
    infer_instance
  have : QuasiIso (sourceHomothetyAtCommonUniverse.{u, v, w} I) :=
    sourceHomothetyAtCommonUniverse_quasiIso I
      (hK.homothetyQuasiIso I ⟨eI.symm⟩ hI ⟨a, b, hGE, hLE⟩)
  exact ⟨(DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max v u w} A).mapIso
      (eK.symm.op.prod eK) ≪≫
    derivedInternalHomModelIso.{u, max v w} Iu a (isStrictlyGE_map_obj U I a) hIu ≪≫
      (asIso (DerivedCategory.Q.map (sourceHomothetyAtCommonUniverse.{u, v, w} I))).symm⟩

/-- The universe lift of a dualizing complex is bounded below. -/
private theorem exists_isGE_lift {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    ∃ a : ℤ, ((ModuleCat.uliftFunctor.{max u w} A).mapDerivedCategory.obj K).IsGE a := by
  let U := ModuleCat.uliftFunctor.{max u w} A
  obtain ⟨a, _, I, _, _, _, ⟨eI⟩⟩ := hK.finiteInjectiveDimension
  let Iu : CochainComplex (ModuleCat.{max v u w} A) ℤ :=
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have : Iu.IsStrictlyGE a := isStrictlyGE_map_obj U I a
  have : (DerivedCategory.Q.obj Iu).IsGE a :=
    (DerivedCategory.isGE_Q_obj_iff Iu a).mpr inferInstance
  let eK : U.mapDerivedCategory.obj K ≅ DerivedCategory.Q.obj Iu :=
    U.mapDerivedCategory.mapIso eI ≪≫ U.mapDerivedCategoryFactors.app I
  exact ⟨a, DerivedCategory.TStructure.t.isGE_of_iso eK.symm a⟩

/-- For a localization `B` of `A`, the base change of `RHom_A(K, K)` to `B` is
`RHom_B(K ⊗ B, K ⊗ B)` if `K` is dualizing. -/
private theorem nonempty_derivedHom_self_localization_iso {A : Type u} {B : Type w}
    [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] (S : Submonoid A)
    [IsLocalization S B] (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    letI KU := (ModuleCat.uliftFunctor.{max u w} A).mapDerivedCategory.obj K
    letI D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, w, v}
      (algebraMap A B)
    Nonempty (D.functor.obj ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max v u w} A).obj
        (Opposite.op KU, KU)) ≅
      (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{w, max v u w} B).obj
        (Opposite.op (D.functor.obj KU), D.functor.obj KU)) := by
  let U := ModuleCat.uliftFunctor.{max u w} A
  let KU := U.mapDerivedCategory.obj K
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, w, v}
    (algebraMap A B)
  have hf : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S)
  let F := ModuleCat.extendScalars.{u, w, max v u w} (algebraMap A B)
  have : F.IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max v u w, u, w} (algebraMap A B)).isLeftAdjoint
  have : (ModuleCat.restrictScalars.{max v u w, u, w} (algebraMap A B)).IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max v u w, u, w} (algebraMap A B)).isRightAdjoint
  have : (ModuleCat.restrictScalars.{max v u w, u, w} (algebraMap A B)).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{max v u w, u, w} (algebraMap A B)).isLeftAdjoint
  have : F.Additive := CategoryTheory.rightExactFunctor_le_additiveFunctor _ _ _
    (by change PreservesFiniteColimits F; infer_instance)
  let α : DerivedCategory.Q ⋙ D.functor ⟶
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := D.comparison
  have : D.functor.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    inferInstanceAs (D.functor.IsLeftDerivedFunctor D.comparison _)
  have := DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange.{u, w, max v u w}
    (algebraMap A B) D.functor α KU KU
    (Or.inr (Or.inr (Or.inl ⟨hf, lifted_pseudoCoherent (B := B) K hK, exists_isGE_lift K hK⟩)))
  exact ⟨asIso (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, w, max v u w}
    (algebraMap A B) D.functor α KU KU)⟩

/-- For a localization `B` of `A`, the homothety `B → RHom_B(K ⊗ B, K ⊗ B)` is a quasi-isomorphism
if `K` is dualizing. -/
private theorem isDerivedHomothetyQuasiIso_localization {A : Type u} {B : Type w}
    [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] (S : Submonoid A)
    [IsLocalization S B] (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    IsDerivedHomothetyQuasiIso
      ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A B)).obj K) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, w, v}
    (algebraMap A B)
  let F := ModuleCat.extendScalars.{u, w, max v u w} (algebraMap A B)
  have : F.IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max v u w, u, w} (algebraMap A B)).isLeftAdjoint
  have : F.Additive := CategoryTheory.rightExactFunctor_le_additiveFunctor _ _ _
    (by change PreservesFiniteColimits F; infer_instance)
  obtain ⟨eA⟩ := nonempty_derivedHom_self_iso.{u, v, w} K hK
  obtain ⟨eB⟩ := nonempty_derivedHom_self_localization_iso (B := B) S K hK
  let U := ModuleCat.uliftFunctor.{w, max u v} A
  let M := ModuleCat.of A (ULift.{v} A)
  let R := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} A) 0).obj M)
  have := localized_extension_model.{u, v, w} (B := B) S R
  exact isDerivedHomothetyQuasiIso_of_iso_single.{w, max u v} (F.obj (U.obj M))
    localizedBaseModuleEquiv.{u, v, w}
    (eB.symm ≪≫ D.functor.mapIso eA ≪≫
      asIso (D.comparison.app R) ≪≫
      DerivedCategory.Q.mapIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
          ((Functor.mapCochainComplexSingleFunctor U 0).app M) ≪≫
        (Functor.mapCochainComplexSingleFunctor F 0).app (U.obj M)))

/-- The derived extension of a dualizing complex along a localization is a dualizing complex
over the localized ring. -/
@[stacks 0A7G]
theorem isDualizingComplex_localization {A : Type u} {B : Type w} [CommRing A] [CommRing B]
    [Algebra A B] [IsNoetherianRing A] (S : Submonoid A) [IsLocalization S B]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    @IsDualizingComplex (A := B) inferInstance
      (IsLocalization.isNoetherianRing S B inferInstance) inferInstance
      ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A B)).obj K) := by
  have : Small.{v} A := small_base_from_dualizing K hK
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing S B inferInstance
  let U := ModuleCat.uliftFunctor.{max u w} A
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, w, v}
    (algebraMap A B)
  let F := ModuleCat.extendScalars.{u, w, max v u w} (algebraMap A B)
  have : F.IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max v u w, u, w} (algebraMap A B)).isLeftAdjoint
  have : F.Additive := CategoryTheory.rightExactFunctor_le_additiveFunctor _ _ _
    (by change PreservesFiniteColimits F; infer_instance)
  refine ⟨?_, finiteCohomology_localization S K hK, isDerivedHomothetyQuasiIso_localization S K hK⟩
  obtain ⟨a, b, I, _, hLE, _, ⟨eI⟩⟩ := hK.finiteInjectiveDimension
  let Iu : CochainComplex (ModuleCat.{max v u w} A) ℤ :=
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have := isStrictlyGE_map_obj U I a
  have := localized_extension_model.{u, v, w} (B := B) S Iu
  let eIu := asIso (D.comparison.app Iu)
  refine ⟨a, b, (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Iu, isStrictlyGE_map_obj F Iu a,
    ?_, fun i ↦ localized_extension_injective S (I.X i),
    ⟨D.functor.mapIso (U.mapDerivedCategory.mapIso eI ≪≫ U.mapDerivedCategoryFactors.app I) ≪≫ eIu⟩⟩
  exact (CochainComplex.isStrictlyLE_iff _ b).mpr fun i hi ↦ F.map_isZero
    (U.map_isZero ((CochainComplex.isStrictlyLE_iff I b).mp hLE i hi))

end Localization

end Dualizing
