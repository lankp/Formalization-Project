/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraInhabitant
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerComparison

/-!
# The exterior power of a sheaf of modules is a sheafification

## Main definitions

* `SheafOfModules.GradedAlgebra.extPowCmp`: the morphism `extCmp` for a sheaf of graded algebras.
* `SheafOfModules.exteriorPieceIso`: the part of degree `n` of an exterior algebra of `M` is the
  sheafification of the exterior power of its sections.

## Main results

* `SheafOfModules.extPowCmp_eq_sheafifyUnit_comp`: the morphism `extPowCmp` is the morphism into the
  sheafification, up to an isomorphism.
* `SheafOfModules.isExteriorAlgebra_sectionwiseExteriorAlgebra_val`: the sheafification of the
  exterior algebra of the sections of `M` is an exterior algebra of `M`.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Sheaf

universe v u w a

/-! ### Semilinear extensionality for the exterior power -/

namespace ExteriorAlgebra

/-- Two semilinear maps out of `⋀^n M` that agree on the products of `n` vectors are equal. -/
theorem powExtₛₗ {R : Type*} [CommRing R] {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module R M] {N : Type*} [AddCommGroup N] [Module S N] {φ : R →+* S} {n : ℕ}
    {f g : (⋀[R]^n M) →ₛₗ[φ] N}
    (h : ∀ s : Fin n → M, f (exteriorPower.ιMulti R n s) = g (exteriorPower.ιMulti R n s)) :
    f = g := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := M))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨s, rfl⟩ := hw; exact h s
  | zero => rw [map_zero, map_zero]
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq]
  | smul r p _ hp => rw [map_smulₛₗ, map_smulₛₗ, hp]

/-- The product of `n + 1` vectors is that of the first `n` times the last. -/
theorem ιMulti_succ_last {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (n : ℕ) (s : Fin (n + 1) → M) :
    ιMulti R (n + 1) s = ιMulti R n (fun i ↦ s i.castSucc) * ι R (s (Fin.last n)) := by
  rw [ιMulti_apply, ιMulti_apply, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton]

end ExteriorAlgebra

/-! ### The comparison with the degree-`n` piece of a graded algebra -/

namespace DCAG.GradedAlgebra

section Comparison

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {Pc : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (A : DCAG.GradedAlgebra Pc) {F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (gen : F ⟶ Pc 1)

/-- The squares of the images of the sections of `F` in degree one are zero. -/
def GenSquareZero : Prop :=
  ∀ (X : Cᵒᵖ) (x : F.obj X), (A.mul 1 1).app X (gen.app X x) (gen.app X x) = 0

/-- The squares of the images of the sections of `F` are zero in the direct sum of the parts. -/
theorem genLin_sq_zero (hs : A.GenSquareZero gen) (X : Cᵒᵖ) (m : F.obj X) :
    A.genLin gen X m * A.genLin gen X m = 0 := by
  rw [genLin_apply, A.incl_mul_incl, hs X m, A.incl_zero]

/-- The homomorphism from the exterior algebra of the sections of `F` to the direct sum of the
parts. -/
noncomputable def extLiftTotal (hs : A.GenSquareZero gen) (X : Cᵒᵖ) :
    ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →+* A.Total X :=
  (ExteriorAlgebra.exists_liftRingHom (fun r x y ↦ A.smul_mul_eq (X := X) r x y)
    (fun r x y ↦ A.mul_smul_eq (X := X) r x y) (A.genLin gen X)
    (A.genLin_sq_zero gen hs X)).choose

/-- The homomorphism `extLiftTotal` on a section of `F`. -/
@[simp]
theorem extLiftTotal_ι (hs : A.GenSquareZero gen) (X : Cᵒᵖ) (m : F.obj X) :
    A.extLiftTotal gen hs X (ExteriorAlgebra.ι _ m) = A.incl 1 (gen.app X m) :=
  (ExteriorAlgebra.exists_liftRingHom (fun r x y ↦ A.smul_mul_eq (X := X) r x y)
    (fun r x y ↦ A.mul_smul_eq (X := X) r x y) (A.genLin gen X)
    (A.genLin_sq_zero gen hs X)).choose_spec.1 m

/-- The homomorphism `extLiftTotal` is linear over the sections of `𝒪`. -/
theorem extLiftTotal_smul (hs : A.GenSquareZero gen) (X : Cᵒᵖ)
    (r : (O ⋙ forget₂ _ RingCat).obj X)
    (z : ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    A.extLiftTotal gen hs X (r • z) = r • A.extLiftTotal gen hs X z :=
  (ExteriorAlgebra.exists_liftRingHom (fun r x y ↦ A.smul_mul_eq (X := X) r x y)
    (fun r x y ↦ A.mul_smul_eq (X := X) r x y) (A.genLin gen X)
    (A.genLin_sq_zero gen hs X)).choose_spec.2 r z

/-- The homomorphism `extLiftTotal` on a product of sections of `F`. -/
theorem extLiftTotal_ιMulti (hs : A.GenSquareZero gen) (X : Cᵒᵖ) (n : ℕ) (s : Fin n → F.obj X) :
    A.extLiftTotal gen hs X (ExteriorAlgebra.ιMulti _ n s) =
      (List.ofFn fun i ↦ A.incl 1 (gen.app X (s i))).prod := by
  rw [ExteriorAlgebra.ιMulti_apply, map_list_prod (A.extLiftTotal gen hs X), List.map_ofFn]
  exact congrArg (fun h : Fin n → A.Total X ↦ (List.ofFn h).prod)
    (funext fun i ↦ A.extLiftTotal_ι gen hs X (s i))

/-- The homomorphism from the exterior power of the sections of `F` to the part of degree `n`. -/
noncomputable def extCmpSections (hs : A.GenSquareZero gen) (n : ℕ) (X : Cᵒᵖ) :
    (⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X)) →ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      (Pc (n : ℤ)).obj X :=
  (A.proj X (n : ℤ)).comp
    (({ toFun := fun z ↦ A.extLiftTotal gen hs X z
        map_add' := fun z z' ↦ map_add (A.extLiftTotal gen hs X) z z'
        map_smul' := fun r z ↦ A.extLiftTotal_smul gen hs X r z } :
          ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →ₗ[(O ⋙ forget₂ _
            RingCat).obj X] A.Total X).comp
      (⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X)).subtype)

/-- The homomorphism `extCmpSections` is the part of degree `n` of `extLiftTotal`. -/
theorem extCmpSections_apply (hs : A.GenSquareZero gen) (n : ℕ) (X : Cᵒᵖ)
    (z : ⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X)) :
    A.extCmpSections gen hs n X z = A.proj X (n : ℤ) (A.extLiftTotal gen hs X z) := rfl

/-- The homomorphism `extCmpSections` on a product of sections of `F`. -/
theorem extCmpSections_ιMulti (hs : A.GenSquareZero gen) (n : ℕ) (X : Cᵒᵖ)
    (s : Fin n → F.obj X) :
    A.extCmpSections gen hs n X (exteriorPower.ιMulti _ n s) =
      A.homogeneousProd X n fun i ↦ gen.app X (s i) := by
  rw [extCmpSections_apply]
  refine Eq.trans (congrArg (fun z ↦ A.proj X (n : ℤ) (A.extLiftTotal gen hs X z))
    (exteriorPower.ιMulti_apply_coe _ n s)) ?_
  rw [A.extLiftTotal_ιMulti gen hs X n s,
    ← A.incl_homogeneousProd X n fun i ↦ gen.app X (s i), A.proj_incl]

/-- The homomorphism `extCmpSections` commutes with restriction. -/
theorem extCmpSections_naturality (hs : A.GenSquareZero gen) (n : ℕ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (z : ⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X)) :
    (Pc (n : ℤ)).map f (A.extCmpSections gen hs n X z) =
      A.extCmpSections gen hs n Y
        (ExteriorAlgebra.powMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) z) := by
  have key : ((Pc (n : ℤ)).restrictₛₗ f).comp (A.extCmpSections gen hs n X) =
      (A.extCmpSections gen hs n Y).comp
        (ExteriorAlgebra.powMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)) := by
    refine ExteriorAlgebra.powExtₛₗ fun s ↦ ?_
    change (Pc (n : ℤ)).map f (A.extCmpSections gen hs n X _) =
      A.extCmpSections gen hs n Y (ExteriorAlgebra.powMapₛₗ n _ (F.restrictₛₗ f) _)
    rw [extCmpSections_ιMulti, A.homogeneousProd_naturality f n,
      ExteriorAlgebra.powMapₛₗ_ιMulti, extCmpSections_ιMulti]
    exact congrArg (A.homogeneousProd Y n)
      (funext fun i ↦ (PresheafOfModules.naturality_apply gen f (s i)).symm)
  exact DFunLike.congr_fun key z

/-- The morphism from the presheaf of exterior powers of `F` to the part of degree `n`. -/
noncomputable def extCmp (hs : A.GenSquareZero gen) (n : ℕ) :
    PresheafOfModules.extPow n F ⟶ Pc (n : ℤ) where
  app X := ModuleCat.ofHom (A.extCmpSections gen hs n X)
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun z ↦
    (A.extCmpSections_naturality gen hs n f z).symm)

/-- The morphism `extCmp` on sections. -/
theorem extCmp_app (hs : A.GenSquareZero gen) (n : ℕ) (X : Cᵒᵖ)
    (z : (PresheafOfModules.extPow n F).obj X) :
    (A.extCmp gen hs n).app X z = A.extCmpSections gen hs n X
      (PresheafOfModules.extPowSections n F X z) := rfl

end Comparison

end DCAG.GradedAlgebra

namespace SheafOfModules.GradedAlgebra

/-! ### The comparison for a sheaf of graded algebras -/

section Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {hO : Presheaf.IsSheaf J (O ⋙ forget₂ CommRingCat RingCat)}
  {M : SheafOfModules.{max w a} (ringSheafOfIsSheaf hO)}
  (A : SheafOfModules.GradedAlgebra.{w, max w a} (ringSheafOfIsSheaf hO)) (gen : M ⟶ A.piece 1)

/-- The morphism `extCmp` for a sheaf of graded algebras. -/
noncomputable def extPowCmp (hgen : SquareZero gen) (n : ℕ) :
    PresheafOfModules.extPow n M.val ⟶ (A.piece (n : ℤ)).val :=
  A.toPresheafGradedAlgebra.extCmp gen.val (fun X x ↦ hgen X x) n

end Sheaf

end SheafOfModules.GradedAlgebra

namespace SheafOfModules

/-! ### The sheafification unit on wedges of degree-one generators -/

section UnitProd

open PresheafOfModules CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {Osharp : Sheaf J CommRingCat.{w}} (a : O ⟶ Osharp.obj)
  [Presheaf.IsLocallyInjective J (toRingCatMap J a)]
  [Presheaf.IsLocallySurjective J (toRingCatMap J a)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat))

/-- The image of a product of sections in the sheafification of the exterior power. -/
theorem sheafifyUnit_extPow_ιMulti (n : ℕ) (X : Cᵒᵖ) (s : Fin n → F.obj X) :
    Hom.app (sheafifyUnit (toRingCatMap J a) (extPow n F)) X
        (exteriorPower.ιMulti ((O ⋙ forget₂ _ RingCat).obj X) n s) =
      (sectionwiseExteriorAlgebra J a F).toPresheafGradedAlgebra.homogeneousProd
        X n fun i ↦ (sectionwiseExteriorAlgebraGen J a F).val.app X
          (Hom.app (sheafifyUnit (toRingCatMap J a) F) X (s i)) := by
  induction n with
  | zero =>
      refine congrArg (fun z ↦ Hom.app (sheafifyUnit (toRingCatMap J a) (extPow 0 F)) X z)
        (Subtype.ext ?_)
      exact (exteriorPower.ιMulti_apply_coe _ 0 s).trans
        (ExteriorAlgebra.ιMulti_zero_apply s)
  | succ n ih =>
      have hcoe : extPowMulApp F n 1 X
            (exteriorPower.ιMulti ((O ⋙ forget₂ _ RingCat).obj X) n fun i ↦ s i.castSucc)
            (Hom.app (extPowGen F) X (s (Fin.last n))) =
          (exteriorPower.ιMulti ((O ⋙ forget₂ _ RingCat).obj X) (n + 1) s) := by
        refine Subtype.ext ((extPowMulSections_coe F n 1 X _ _).trans ?_)
        refine Eq.trans ?_ (exteriorPower.ιMulti_apply_coe _ (n + 1) s).symm
        exact (congrArg₂ (· * ·) (exteriorPower.ιMulti_apply_coe _ n _)
          (extPowGen_coe F X (s (Fin.last n)))).trans
          (ExteriorAlgebra.ιMulti_succ_last n s).symm
      have hlast := (extPowGradedAlgebra F).extend.sheafifyGen_unit (toRingCatMap J a)
        (extPowGen F) X (s (Fin.last n))
      refine Eq.trans (congrArg (fun z ↦
        Hom.app (sheafifyUnit (toRingCatMap J a) (extPow (n + 1) F)) X z) hcoe.symm) ?_
      refine Eq.trans ((extPowGradedAlgebra F).extend.sheafify_mul_unit
        (toRingCatMap J a) (n : ℤ) 1 X _ _).symm ?_
      exact GradedAlgebra.mul_congr (n : ℤ) 1 X (ih fun i ↦ s i.castSucc) hlast.symm

end UnitProd

/-! ### The comparison morphism of Tag 01CG becomes an isomorphism -/

section Sheafification

open PresheafOfModules CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (M : SheafOfModules.{w} (toRingCat J Osharp))
  (A : GradedAlgebra.{w, w} (toRingCat J Osharp)) (gen : M ⟶ A.piece 1)
  (hgen : GradedAlgebra.SquareZero gen)
  (hA : GradedAlgebra.IsExteriorAlgebra A gen)

/-- The homomorphism from the sheafification of the exterior algebra of the sections of `M` to an
exterior algebra of `M`. -/
noncomputable def exteriorDesc :
    GradedAlgebra.UnitalHom (sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val) A :=
  (isExteriorAlgebra_sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).desc A
    ((sheafifySectionsIso M).hom ≫ gen)
    (hA.comp_iso (sheafifySectionsIso M).hom (sheafifySectionsIso M).isIso_hom).1

/-- The part of degree `n` of an exterior algebra of `M` is the sheafification of the exterior power
of its sections. -/
noncomputable def exteriorPieceIso (n : ℤ) :
    (sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).piece n ≅ A.piece n :=
  (isExteriorAlgebra_sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).pieceIso
    (hA.comp_iso (sheafifySectionsIso M).hom (sheafifySectionsIso M).isIso_hom) n

/-- The homomorphism `exteriorDesc` in degree one. -/
theorem exteriorDesc_gen (X : Cᵒᵖ) (m : M.val.obj X) :
    ((exteriorDesc M A gen hA).app 1).val.app X
        ((sectionwiseExteriorAlgebraGen J (𝟙 Osharp.obj) M.val).val.app X
          (Hom.app (sheafifyUnit (toRingCatMap J (𝟙 Osharp.obj)) M.val) X m)) =
      gen.val.app X m :=
  (SheafOfModules.hom_congr_app_apply
    ((isExteriorAlgebra_sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).desc_extends A
      ((sheafifySectionsIso M).hom ≫ gen)
      (hA.comp_iso (sheafifySectionsIso M).hom (sheafifySectionsIso M).isIso_hom).1) X _).trans
    (congrArg (fun z ↦ gen.val.app X z) (sheafifySectionsIso_hom_unit M X m))

/-- The morphism `extPowCmp` is the morphism into the sheafification, up to an isomorphism. -/
theorem extPowCmp_eq_sheafifyUnit_comp (n : ℕ) :
    A.extPowCmp (hO := (toRingCat J Osharp).property) gen hgen n =
      sheafifyUnit (toRingCatMap J (𝟙 Osharp.obj)) (extPow n M.val) ≫
        (SheafOfModules.forget (toRingCat J Osharp)).map
          (exteriorPieceIso M A gen hA (n : ℤ)).hom := by
  refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext ?_
  refine ExteriorAlgebra.powExtₛₗ fun s ↦ ?_
  refine Eq.trans (DCAG.GradedAlgebra.extCmpSections_ιMulti A.toPresheafGradedAlgebra gen.val
    (fun X x ↦ hgen X x) n X s) ?_
  refine Eq.symm (Eq.trans (congrArg
    (fun z ↦ ((exteriorDesc M A gen hA).app (n : ℤ)).val.app X z)
    (sheafifyUnit_extPow_ιMulti (𝟙 Osharp.obj) M.val n X s)) ?_)
  refine Eq.trans (GradedAlgebra.UnitalHom.app_homogeneousProd
    (exteriorDesc M A gen hA) X n _) ?_
  exact congrArg (A.toPresheafGradedAlgebra.homogeneousProd X n)
    (funext fun i ↦ exteriorDesc_gen M A gen hA X (s i))

/-- The sheafification of the exterior algebra of the sections of `M` is an exterior algebra of `M`.
-/
theorem isExteriorAlgebra_sectionwiseExteriorAlgebra_val :
    GradedAlgebra.IsExteriorAlgebra (sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val)
      ((sheafifySectionsIso M).inv ≫
        sectionwiseExteriorAlgebraGen J (𝟙 Osharp.obj) M.val) :=
  (isExteriorAlgebra_sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).comp_iso
    (sheafifySectionsIso M).inv (sheafifySectionsIso M).isIso_inv

end Sheafification

end SheafOfModules

end
