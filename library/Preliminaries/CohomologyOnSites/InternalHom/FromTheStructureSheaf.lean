/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/FromTheStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
import Preliminaries.Tags.StacksAttribute

/-!
# `SheafHom` and `RSheafHom` from the structure sheaf

Let `X` be a ringed site and write `O[0]` for the structure sheaf as a complex in degree zero. The
evaluation at the section `1` is an isomorphism `SheafHom(O[0], I) ≅ I` for a complex `I` of
`O`-modules. It gives an isomorphism of `RSheafHom(O[0], -)` with the identity functor of `D(O)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.structureSheafComplex`: the complex `O[0]`.
* `AlgebraicGeometry.RingedSite.structureSheafHomIso`: the isomorphism `SheafHom(O[0], I) ≅ I`.
* `AlgebraicGeometry.RingedSite.derivedStructureSheafHomIso`,
  `AlgebraicGeometry.RingedSite.derivedStructureSheafHomNatIso`: the isomorphism
  `RSheafHom(O[0], Z) ≅ Z`, for an object `Z` and as an isomorphism of functors.

## Main results

* `AlgebraicGeometry.RingedSite.structureSheafHomEvaluation_apply`: the isomorphism is the
  evaluation at `1`.
* `AlgebraicGeometry.RingedSite.derivedStructureSheafHomIso_model`: the isomorphism in `D(O)` for a
  K-injective complex.

## References

* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w d

namespace AlgebraicGeometry.RingedSite

section StructureSheaf

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The complex `O[0]`: the structure sheaf in degree zero. -/
abbrev structureSheafComplex :
    CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ :=
  (HomologicalComplex.single (SheafOfModules.{w} (ringSheaf X.O))
    (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit (ringSheaf X.O))

/-- The section `1` of `O[0]` in degree zero over `U`. -/
abbrev structureSheafOne (U : X.C) : ((structureSheafComplex X).X 0).val.obj (op U) :=
  (1 : (ringSheaf X.O).obj.obj (op U))

omit [HasSheafify X.J AddCommGrpCat] [X.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The restriction of the section `1` is `1`. -/
lemma structureSheafOne_restrict {U V : X.C} (g : V ⟶ U) :
    ((structureSheafComplex X).X 0).val.map g.op (structureSheafOne X U) =
      structureSheafOne X V :=
  PresheafOfModules.unit_map_one (ringSheaf X.O).obj g.op

variable
  [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf X.O))]

/-- The object `O[0]` of the derived category. -/
abbrev derivedStructureSheaf :
    DerivedCategory (SheafOfModules.{w} (ringSheaf X.O)) :=
  DerivedCategory.Q.obj (structureSheafComplex X)

/-- The object `O[0]` of the derived category is the image of `O` under the inclusion of the modules
in degree zero. -/
lemma derivedStructureSheaf_eq_singleFunctor_obj :
    derivedStructureSheaf X =
      (DerivedCategory.singleFunctor
          (SheafOfModules.{w} (ringSheaf X.O)) 0).obj
        (SheafOfModules.unit (ringSheaf X.O)) := rfl

end StructureSheaf

variable (X : RingedSite.{u, u, u})

section Complex

variable {I J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The value at `1` of a section over `U` of `SheafHom(O[0], I)` of degree `n`. -/
def evalAtOneFun
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (n : ℤ) (U : X.C)
    (s : ((sheafHomComplex X (structureSheafComplex X) I).obj.X n).val.obj (op U)) :
    (I.X n).val.obj (op U) :=
  applyHomSection X (sheafHomComplex X (structureSheafComplex X) I) U n 0 n (zero_add n) s
    (structureSheafOne X U)

/-- The value at `1` is additive in the section of `SheafHom(O[0], I)`. -/
lemma evalAtOneFun_add (n : ℤ) (U : X.C)
    (s t : ((sheafHomComplex X (structureSheafComplex X) I).obj.X n).val.obj (op U)) :
    evalAtOneFun X I n U (s + t) = evalAtOneFun X I n U s + evalAtOneFun X I n U t :=
  applyHomSection_add_left X _ U n 0 n (zero_add n) s t _

/-- The value at `1` is linear in the section of `SheafHom(O[0], I)`. -/
lemma evalAtOneFun_smul (n : ℤ) (U : X.C)
    (r : (ringSheaf X.O).obj.obj (op U))
    (s : ((sheafHomComplex X (structureSheafComplex X) I).obj.X n).val.obj (op U)) :
    evalAtOneFun X I n U (r • s) = r • evalAtOneFun X I n U s :=
  applyHomSection_smul_left X _ U r n 0 n (zero_add n) s _

/-- The value at `1` is compatible with restriction. -/
lemma evalAtOneFun_restrict (n : ℤ) {U V : X.C} (g : V ⟶ U)
    (s : ((sheafHomComplex X (structureSheafComplex X) I).obj.X n).val.obj (op U)) :
    evalAtOneFun X I n V (restrictSection X g s) =
      restrictSection X g (evalAtOneFun X I n U s) := by
  rw [evalAtOneFun, ← applyHomSectionOver_restrict, ← structureSheafOne_restrict X g,
    applyHomSectionOver_map, evalAtOneFun]

/-- The value at `1` is compatible with the differentials. -/
lemma evalAtOneFun_differential (n n' : ℤ) (hnn' : n + 1 = n') (U : X.C)
    (s : ((sheafHomComplex X (structureSheafComplex X) I).obj.X n).val.obj (op U)) :
    evalAtOneFun X I n' U
        (((sheafHomComplex X (structureSheafComplex X) I).obj.d n n').val.app (op U) s) =
      (I.d n n').val.app (op U) (evalAtOneFun X I n U s) := by
  subst hnn'
  have hzero : ((structureSheafComplex X).d 0 (0 + 1)).val.app (op U)
      (structureSheafOne X U) = 0 :=
    congrArg (fun φ : (structureSheafComplex X).X 0 ⟶ (structureSheafComplex X).X (0 + 1) ↦
      φ.val.app (op U) (structureSheafOne X U)) (HomologicalComplex.single_obj_d _ _ _ _ _)
  have hvanish : applyHomSectionOver X (sheafHomComplex X (structureSheafComplex X) I) U U (𝟙 U)
      n (0 + 1) (n + 1) (by lia) s
      (((structureSheafComplex X).d 0 (0 + 1)).val.app (op U) (structureSheafOne X U)) = 0 := by
    rw [hzero]
    exact map_zero _
  simp only [evalAtOneFun, applyHomSection]
  rw [applyHomSectionOver_differential X _ U U (𝟙 U) n 0 n (n + 1) (zero_add n) rfl s _,
    hvanish, smul_zero, add_zero]

/-- The evaluation at `1` in degree `n`: the morphism `SheafHom(O[0], I)ⁿ ⟶ Iⁿ`. -/
def evalAtOneHom
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (n : ℤ) :
    (sheafHomComplex X (structureSheafComplex X) I).obj.X n ⟶ I.X n :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom
      { toFun := fun s ↦ evalAtOneFun X I n U.unop s
        map_add' := fun s t ↦ evalAtOneFun_add X n U.unop s t
        map_smul' := fun r s ↦ evalAtOneFun_smul X n U.unop r s }
     naturality := by
       rintro ⟨U⟩ ⟨V⟩ ⟨g : V ⟶ U⟩
       exact ModuleCat.hom_ext (LinearMap.ext fun s ↦ evalAtOneFun_restrict X n g s) }⟩

/-- The evaluation at `1`: the morphism `SheafHom(O[0], I) ⟶ I` of complexes. -/
def structureSheafHomEvaluation
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    (sheafHomComplex X (structureSheafComplex X) I).obj ⟶ I where
  f n := evalAtOneHom X I n
  comm' n n' h :=
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext
      (LinearMap.ext fun s ↦ (evalAtOneFun_differential X n n' h U.unop s).symm))

/-- The evaluation at `1` in degree `n`. -/
lemma structureSheafHomEvaluation_f
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (n : ℤ) :
    (structureSheafHomEvaluation X I).f n = evalAtOneHom X I n := rfl

/-- The morphism `SheafHom(O[0], I) ⟶ I` takes a section to its value at `1`. -/
lemma structureSheafHomEvaluation_apply
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (n : ℤ) (U : X.C)
    (s : ((sheafHomComplex X (structureSheafComplex X) I).obj.X n).val.obj (op U)) :
    ((structureSheafHomEvaluation X I).f n).val.app (op U) s =
      applyHomSection X (sheafHomComplex X (structureSheafComplex X) I) U n 0 n (zero_add n) s
        (structureSheafOne X U) :=
  rfl

/-- A cochain from a complex in degree zero is determined by its value in degree zero, which is
arbitrary. -/
private lemma cochain_v_zero_bijective {A : Type*} [Category A] [Preadditive A]
    (K L : CochainComplex A ℤ) (n : ℤ) (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p)) :
    Function.Bijective (fun z : Cochain K L n ↦ z.v 0 n (zero_add n)) := by
  refine ⟨fun z w h ↦ Cochain.ext _ _ fun p q hpq ↦ ?_,
    fun f ↦ ⟨Cochain.single f n, Cochain.single_v f n (zero_add n)⟩⟩
  by_cases hp : p = 0
  · subst hp
    obtain rfl : q = n := by lia
    exact h
  · exact (hK p hp).eq_of_src _ _

/-- The evaluation at `1` is bijective on the sections over `U`. -/
lemma evalAtOneFun_bijective
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (n : ℤ)
    (U : X.C) : Function.Bijective (evalAtOneFun X I n U) :=
  (unitOverHomEquiv X (I.X n) U).bijective.comp
    ((cochain_v_zero_bijective _ _ n fun p hp ↦ (SheafOfModules.overFunctor _ U).map_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ p hp)).comp
      ((sheafHomComplex X (structureSheafComplex X) I).sectionsEquiv U n).bijective)

/-- The evaluation at `1` in degree `n` is an isomorphism. -/
instance isIso_evalAtOneHom
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (n : ℤ) :
    IsIso (evalAtOneHom X I n) := by
  have (U : X.Cᵒᵖ) : IsIso ((evalAtOneHom X I n).val.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (evalAtOneFun_bijective X I n U.unop)
  have : IsIso ((SheafOfModules.forget _).map (evalAtOneHom X I n)) :=
    (PresheafOfModules.isoMk (fun U ↦ asIso ((evalAtOneHom X I n).val.app U))
      fun _ _ g ↦ (evalAtOneHom X I n).val.naturality g).isIso_hom
  have := (SheafOfModules.fullyFaithfulForget.{u} (ringSheaf X.O)).reflectsIsomorphisms
  exact isIso_of_reflects_iso (evalAtOneHom X I n) (SheafOfModules.forget _)

/-- The evaluation at `1` is an isomorphism of complexes. -/
instance isIso_structureSheafHomEvaluation
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    IsIso (structureSheafHomEvaluation X I) := by
  have h (n : ℤ) : IsIso ((structureSheafHomEvaluation X I).f n) := by
    rw [structureSheafHomEvaluation_f]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The isomorphism `SheafHom(O[0], I) ≅ I`: the evaluation at `1`. -/
def structureSheafHomIso
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    (sheafHomComplex X (structureSheafComplex X) I).obj ≅ I :=
  asIso (structureSheafHomEvaluation X I)

/-- The evaluation `SheafHom(O[0], I) ⟶ I` is natural in `I`. -/
lemma structureSheafHomEvaluation_naturality (g : I ⟶ J) :
    homMap X (𝟙 (structureSheafComplex X)) g ≫ structureSheafHomEvaluation X J =
      structureSheafHomEvaluation X I ≫ g := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  change ((structureSheafHomEvaluation X J).f n).val.app U
      (((homMap X (𝟙 (structureSheafComplex X)) g).f n).val.app U s) =
    (g.f n).val.app U (((structureSheafHomEvaluation X I).f n).val.app U s)
  rw [structureSheafHomEvaluation_apply, structureSheafHomEvaluation_apply,
    applyHomSection_homMap X (𝟙 (structureSheafComplex X)) g U.unop n 0 n (zero_add n) s _]
  rfl

/-- A section of `O[0]` in a nonzero degree is zero. -/
lemma structureSheafComplex_section_eq_zero (U : X.C) {r : ℤ} (hr : r ≠ 0)
    (b : ((structureSheafComplex X).X r).val.obj (op U)) : b = 0 := by
  have h : 𝟙 ((structureSheafComplex X).X r) = 0 :=
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ r hr).eq_of_src _ _
  exact congrArg (fun φ : (structureSheafComplex X).X r ⟶ (structureSheafComplex X).X r ↦
    φ.val.app (op U) b) h

/-- The value at `1` of the section of `SheafHom(O[0], I)` given by a section `w` of `I` is `w`. -/
lemma applyHomSection_structureSheafHomIso_inv
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (U : X.C) (n : ℤ)
    (w : (I.X n).val.obj (op U)) :
    applyHomSection X (sheafHomComplex X (structureSheafComplex X) I) U n 0 n (zero_add n)
        (((structureSheafHomIso X I).inv.f n).val.app (op U) w) (structureSheafOne X U) = w :=
  congrArg (fun φ : I ⟶ I ↦ (φ.f n).val.app (op U) w) (structureSheafHomIso X I).inv_hom_id

end Complex

section Derived

variable
  [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]

/-- The isomorphism `RSheafHom(O[0], I) ≅ I` for a K-injective complex `I`. -/
def derivedStructureSheafHomModelIso
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] :
    ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).obj
        (DerivedCategory.Q.obj I) ≅ DerivedCategory.Q.obj I :=
  derivedSheafHomComparison X (structureSheafComplex X) I ≪≫
    DerivedCategory.Q.mapIso (structureSheafHomIso X I)

/-- The isomorphism `RSheafHom(O[0], I) ≅ I` is natural for morphisms of K-injective complexes. -/
private lemma derivedStructureSheafHomModelIso_naturality
    {I J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [J.IsKInjective]
    (g : I ⟶ J) :
    ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).map
          (DerivedCategory.Q.map g) ≫ (derivedStructureSheafHomModelIso X J).hom =
      (derivedStructureSheafHomModelIso X I).hom ≫ DerivedCategory.Q.map g := by
  have h : ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).map
        (DerivedCategory.Q.map g) ≫
        (derivedSheafHomComparison X (structureSheafComplex X) J).hom =
      (derivedSheafHomComparison X (structureSheafComplex X) I).hom ≫
        DerivedCategory.Q.map (homMap X (𝟙 (structureSheafComplex X)) g) := by
    simpa only [CategoryTheory.Functor.map_id, op_id, NatTrans.id_app, Category.id_comp]
      using derivedSheafHomComparison_naturality X (𝟙 (structureSheafComplex X)) g
  dsimp only [derivedStructureSheafHomModelIso, Iso.trans_hom, Functor.mapIso_hom,
    structureSheafHomIso, asIso_hom]
  rw [← Category.assoc]
  refine (congrArg
    (fun φ ↦ φ ≫ DerivedCategory.Q.map (structureSheafHomEvaluation X J)) h).trans ?_
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
    structureSheafHomEvaluation_naturality, CategoryTheory.Functor.map_comp, Category.assoc]

/-- The isomorphism `RSheafHom(O[0], I) ≅ I` is natural for morphisms in `D(O)` between K-injective
complexes. -/
private lemma derivedStructureSheafHomModelIso_naturality_derived
    {I J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [J.IsKInjective]
    (φ : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj J) :
    ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).map φ ≫
        (derivedStructureSheafHomModelIso X J).hom =
      (derivedStructureSheafHomModelIso X I).hom ≫ φ := by
  obtain ⟨g, rfl⟩ := exists_Q_map_eq_of_isKInjective X φ
  exact derivedStructureSheafHomModelIso_naturality X g

/-- The isomorphism `RSheafHom(O[0], Z) ≅ Z` for an object `Z` of `D(O)`. -/
def derivedStructureSheafHomIso
    (Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).obj Z ≅ Z :=
  ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).mapIso
      (kInjectiveModelIso X Z).symm ≪≫
    derivedStructureSheafHomModelIso X (kInjectiveModel X Z) ≪≫ kInjectiveModelIso X Z

/-- The isomorphism `RSheafHom(O[0], Z) ≅ Z` is natural in `Z`. -/
lemma derivedStructureSheafHomIso_naturality
    {Z W : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (φ : Z ⟶ W) :
    ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).map φ ≫
        (derivedStructureSheafHomIso X W).hom =
      (derivedStructureSheafHomIso X Z).hom ≫ φ := by
  have h := derivedStructureSheafHomModelIso_naturality_derived X
    ((kInjectiveModelIso X Z).hom ≫ φ ≫ (kInjectiveModelIso X W).inv)
  have h' := congrArg (fun ψ ↦
    ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).map
      (kInjectiveModelIso X Z).inv ≫ ψ ≫ (kInjectiveModelIso X W).hom) h
  simpa [derivedStructureSheafHomIso, Functor.map_comp, Category.assoc] using h'

/-- For a K-injective complex `I`, the isomorphism `RSheafHom(O[0], I) ≅ I` is
`RSheafHom(O[0], I) ≅ SheafHom(O[0], I)` followed by the evaluation at `1`. -/
theorem derivedStructureSheafHomIso_model
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] :
    (derivedStructureSheafHomIso X (DerivedCategory.Q.obj I)).hom =
      (derivedSheafHomComparison X (structureSheafComplex X) I).hom ≫
        DerivedCategory.Q.map (structureSheafHomEvaluation X I) := by
  dsimp only [derivedStructureSheafHomIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, derivedStructureSheafHomModelIso_naturality_derived,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The functor `RSheafHom(O[0], -)` is isomorphic to the identity. -/
def derivedStructureSheafHomNatIso :
    (derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X)) ≅
      𝟭 (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :=
  NatIso.ofComponents (derivedStructureSheafHomIso X)
    fun φ ↦ derivedStructureSheafHomIso_naturality X φ

end Derived

end AlgebraicGeometry.RingedSite

end
