/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalConeOfImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Mathlib.RingTheory.PiTensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.UniversalProperty
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraToAlgebraSheaf

/-!
# The symmetric algebra of a module on an algebraic space

## Main definitions

* `gradedAlgebraSheaf`: the sheaf of commutative algebras of a sheaf of graded algebras with
  commutative multiplication.
* `symmetricAlgebra`: the symmetric algebra `Sym F` of a module `F`, a sheaf of graded algebras.
* `symmetricAlgebraGen`: the inclusion of `F` in degree one.
* `symmetricAlgebraSheaf`: `Sym F` as a sheaf of commutative algebras.

## Main results

* `isSymmetricAlgebra_symmetricAlgebra`: the universal property of `Sym F`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 09RU
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t

namespace AlgebraicGeometry.Space

section CommRingSheaf

variable {C : Type u} [Category.{v} C]

/-- A presheaf of rings whose sections commute, as a presheaf of commutative rings. -/
def commRingPresheafOfMulComm (P : Cᵒᵖ ⥤ RingCat.{w})
    (h : ∀ (W : Cᵒᵖ) (a b : P.obj W), a * b = b * a) : Cᵒᵖ ⥤ CommRingCat.{w} where
  obj W := DCAG.CommRingSheaf.ofRingCat (P.obj W) (h W)
  map {W W'} f := DCAG.CommRingSheaf.ofRingCatHom (h W) (h W') (P.map f)
  map_id W := by ext x; exact congrArg (fun g ↦ RingCat.Hom.hom g x) (P.map_id W)
  map_comp f g := by ext x; exact congrArg (fun g ↦ RingCat.Hom.hom g x) (P.map_comp f g)

/-- If a presheaf of rings with commuting sections is a sheaf, then so is the presheaf of
commutative rings. -/
theorem isSheaf_commRingPresheafOfMulComm (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ RingCat.{w})
    (h : ∀ (W : Cᵒᵖ) (a b : P.obj W), a * b = b * a) (hP : Presheaf.IsSheaf J P) :
    Presheaf.IsSheaf J (commRingPresheafOfMulComm P h) :=
  Presheaf.isSheaf_of_isSheaf_comp J (commRingPresheafOfMulComm P h)
    (forget₂ CommRingCat.{w} RingCat.{w}) hP

/-- A sheaf of rings whose sections commute, as a sheaf of commutative rings. -/
def commRingSheafOfMulComm {J : GrothendieckTopology C} (T : Sheaf J RingCat.{w})
    (h : ∀ (W : Cᵒᵖ) (a b : T.obj.obj W), a * b = b * a) : Sheaf J CommRingCat.{w} :=
  ⟨commRingPresheafOfMulComm T.obj h, isSheaf_commRingPresheafOfMulComm J T.obj h T.property⟩

end CommRingSheaf

section MulComm

variable {C : Type u} [Category.{v} C]

/-- Equal sections of equal degree have the same image in the ungraded algebra. -/
private theorem incl_eq_incl_of_heq {R : Cᵒᵖ ⥤ RingCat.{t}} {ι : Type} [DecidableEq ι] [AddMonoid ι]
    {P : ι → PresheafOfModules.{w} R} (A : DCAG.GradedAlgebra P) {W : Cᵒᵖ} {i j : ι}
    (hij : i = j) {x : (P i).obj W} {y : (P j).obj W} (hxy : HEq x y) :
    A.incl i x = A.incl j y := by
  subst hij
  rw [eq_of_heq hxy]

/-- If the multiplication of a graded algebra is commutative on homogeneous sections, then the
ungraded algebra is commutative. -/
private theorem mul_comm_total {R : Cᵒᵖ ⥤ RingCat.{t}} {ι : Type} [DecidableEq ι] [AddMonoid ι]
    {P : ι → PresheafOfModules.{w} R} (A : DCAG.GradedAlgebra P)
    (hadd : ∀ i j : ι, i + j = j + i)
    (hc : ∀ (i j : ι) (W : Cᵒᵖ) (x : (P i).obj W) (y : (P j).obj W),
      HEq ((A.mul i j).app W x y) ((A.mul j i).app W y x))
    (W : Cᵒᵖ) (a b : A.Total W) : a * b = b * a := by
  induction a using A.incl_induction with
  | incl i x =>
    induction b using A.incl_induction with
    | incl j y =>
      rw [A.incl_mul_incl, A.incl_mul_incl]
      exact incl_eq_incl_of_heq A (hadd i j) (hc i j W x y)
    | _ => simp_all [mul_add, add_mul]
  | _ => simp_all [mul_add, add_mul]

/-- If the multiplication of a sheaf of graded algebras is commutative on homogeneous sections, then
the ungraded sheaf of algebras is commutative. -/
theorem mul_comm_ungradedSheaf {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [HasSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
    [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
    (A : SheafOfModules.GradedAlgebra.{w, w} R)
    (hc : ∀ (i j : ℤ) (W : Cᵒᵖ) (a : (A.piece i).val.obj W) (b : (A.piece j).val.obj W),
      HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))
    (W : Cᵒᵖ) (s t : A.ungradedSheaf.obj.obj W) : s * t = t * s :=
  A.toPresheafGradedAlgebra.mul_comm_totalSheaf J
    (mul_comm_total A.toPresheafGradedAlgebra (fun i j ↦ add_comm i j) hc) W s t

end MulComm

section IsoSource

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {M N : SheafOfModules.{w} R} {A : SheafOfModules.GradedAlgebra.{w, w} R}

/-- If `A` with `ι : M ⟶ A₁` is the symmetric algebra of `M` and `e : M ≅ N`, then `A` with `e⁻¹ ≫
ι` is the symmetric algebra of `N`. -/
theorem isSymmetricAlgebra_of_iso_source (e : M ≅ N) {ι : M ⟶ A.piece 1}
    (h : SheafOfModules.GradedAlgebra.IsSymmetricAlgebra A ι) :
    SheafOfModules.GradedAlgebra.IsSymmetricAlgebra A (e.inv ≫ ι) := by
  refine ⟨fun U s u ↦ h.1 U (e.inv.val.app U s) (e.inv.val.app U u), fun T κ hκ ↦ ?_⟩
  obtain ⟨g, hg, hgu⟩ := h.2 T (e.hom ≫ κ)
    fun U s u ↦ hκ U (e.hom.val.app U s) (e.hom.val.app U u)
  refine ⟨g, ?_, fun h' hh' ↦ hgu h' ?_⟩
  · refine (Category.assoc _ _ _).trans ?_
    rw [hg, Iso.inv_hom_id_assoc]
  · have hh'' : e.inv ≫ ι ≫ h'.app 1 = κ := (Category.assoc _ _ _).symm.trans hh'
    exact ((Iso.inv_comp_eq e).mp hh'')

end IsoSource

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A sheaf of graded algebras with commutative multiplication on homogeneous sections, as a sheaf
of commutative algebras. -/
def gradedAlgebraSheaf (W : AlgebraicSpaces B S hS)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS W))
    (hc : ∀ (i j : ℤ) (V : (SmallEtale B S hS W.1)ᵒᵖ) (a : (A.piece i).val.obj V)
      (b : (A.piece j).val.obj V), HEq ((A.mul i j).app V a b) ((A.mul j i).app V b a)) :
    AlgebraSheaf.{u, u} B S hS W.1 W.2 where
  right := commRingSheafOfMulComm A.ungradedSheaf (mul_comm_ungradedSheaf A hc)
  algebraMap V := (A.ungradedStructureMap.hom.app V).hom
  algebraMap_natural f r :=
    (ConcreteCategory.congr_hom (A.ungradedStructureMap.hom.naturality f) r).symm

section SymmetricAlgebra

/-- The identity of the structure sheaf is locally injective. -/
theorem isLocallyInjective_id_structureRingSheaf (W : AlgebraicSpaces B S hS) :
    Presheaf.IsLocallyInjective (SmallEtale.topology B S hS W.1)
      (𝟙 ((structureSheaf B S hS W.1 W.2).obj ⋙ forget₂ CommRingCat.{u} RingCat.{u})) :=
  inferInstance

/-- The identity of the structure sheaf is locally surjective. -/
theorem isLocallySurjective_id_structureRingSheaf (W : AlgebraicSpaces B S hS) :
    Presheaf.IsLocallySurjective (SmallEtale.topology B S hS W.1)
      (𝟙 ((structureSheaf B S hS W.1 W.2).obj ⋙ forget₂ CommRingCat.{u} RingCat.{u})) :=
  inferInstance

/-- On the small étale site, the local isomorphisms of presheaves of abelian groups are the locally
bijective morphisms. -/
theorem wEqualsLocallyBijective_smallEtale (W : AlgebraicSpaces B S hS) :
    (SmallEtale.topology B S hS W.1).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

/-- Presheaves of abelian groups on the small étale site have an associated sheaf. -/
theorem hasWeakSheafify_smallEtale (W : AlgebraicSpaces B S hS) :
    HasWeakSheafify (SmallEtale.topology B S hS W.1) AddCommGrpCat.{u} :=
  inferInstance

variable (W : AlgebraicSpaces B S hS) (F : SheafOfModules.{u} (structureRingSheaf B S hS W))

/-- The symmetric algebra `Sym F` of a module `F`, as a sheaf of graded algebras: in degree `n` the
sheaf associated with `U ↦ Symⁿ F(U)`. -/
def symmetricAlgebra : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS W) :=
  @PresheafOfModules.symmetricAlgebraSheafify.{u, u + 1, u, u} _ _
    (SmallEtale.topology B S hS W.1) (structureSheaf B S hS W.1 W.2).obj
    (structureRingSheaf B S hS W) (𝟙 _) (isLocallyInjective_id_structureRingSheaf B S hS W)
    (isLocallySurjective_id_structureRingSheaf B S hS W)
    (wEqualsLocallyBijective_smallEtale B S hS W) (hasWeakSheafify_smallEtale B S hS W) F.val

/-- The module associated with the presheaf underlying `F` is `F`. -/
def symmetricAlgebraSheafificationIso :
    (PresheafOfModules.sheafification.{u}
        (α := 𝟙 (structureRingSheaf B S hS W).obj)).obj F.val ≅ F :=
  (asIso (PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (structureRingSheaf B S hS W).obj)).counit).app F

/-- The inclusion of `F` in the degree one part of `Sym F`. -/
def symmetricAlgebraGen : F ⟶ (symmetricAlgebra B S hS W F).piece 1 :=
  (symmetricAlgebraSheafificationIso B S hS W F).inv ≫
    @PresheafOfModules.symmetricAlgebraSheafifyGen.{u, u + 1, u, u} _ _
      (SmallEtale.topology B S hS W.1) (structureSheaf B S hS W.1 W.2).obj
      (structureRingSheaf B S hS W) (𝟙 _) (isLocallyInjective_id_structureRingSheaf B S hS W)
      (isLocallySurjective_id_structureRingSheaf B S hS W)
      (wEqualsLocallyBijective_smallEtale B S hS W) (hasWeakSheafify_smallEtale B S hS W) F.val

/-- The algebra `Sym F` with the inclusion of `F` is the symmetric algebra of `F`. -/
theorem isSymmetricAlgebra_symmetricAlgebra :
    SheafOfModules.GradedAlgebra.IsSymmetricAlgebra (symmetricAlgebra B S hS W F)
      (symmetricAlgebraGen B S hS W F) :=
  isSymmetricAlgebra_of_iso_source (symmetricAlgebraSheafificationIso B S hS W F)
    (@PresheafOfModules.isSymmetricAlgebra_symmetricAlgebraSheafify.{u, u + 1, u, u} _ _
      (SmallEtale.topology B S hS W.1) (structureSheaf B S hS W.1 W.2).obj
      (structureRingSheaf B S hS W) (𝟙 _) (isLocallyInjective_id_structureRingSheaf B S hS W)
      (isLocallySurjective_id_structureRingSheaf B S hS W)
      (wEqualsLocallyBijective_smallEtale B S hS W) (hasWeakSheafify_smallEtale B S hS W) F.val)

/-- The multiplication of `Sym F` is commutative on homogeneous sections. -/
theorem symmetricAlgebra_mul_comm (i j : ℤ) (V : (SmallEtale B S hS W.1)ᵒᵖ)
    (a : ((symmetricAlgebra B S hS W F).piece i).val.obj V)
    (b : ((symmetricAlgebra B S hS W F).piece j).val.obj V) :
    HEq (((symmetricAlgebra B S hS W F).mul i j).app V a b)
      (((symmetricAlgebra B S hS W F).mul j i).app V b a) :=
  @PresheafOfModules.symmetricAlgebraSheafify_mul_comm.{u, u + 1, u, u} _ _
    (SmallEtale.topology B S hS W.1) (structureSheaf B S hS W.1 W.2).obj
    (structureRingSheaf B S hS W) (𝟙 _) (isLocallyInjective_id_structureRingSheaf B S hS W)
    (isLocallySurjective_id_structureRingSheaf B S hS W)
    (wEqualsLocallyBijective_smallEtale B S hS W) (hasWeakSheafify_smallEtale B S hS W) F.val
    i j V a b

/-- The symmetric algebra `Sym F` as a sheaf of commutative algebras. -/
def symmetricAlgebraSheaf : AlgebraSheaf.{u, u} B S hS W.1 W.2 :=
  gradedAlgebraSheaf B S hS W (symmetricAlgebra B S hS W F)
    (symmetricAlgebra_mul_comm B S hS W F)

end SymmetricAlgebra

end AlgebraicGeometry.Space

end
