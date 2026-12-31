/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/AlgebraSheafIdealQuotientLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafIdealQuotient
public import Preliminaries.ModulesOnSites.Sheaf.KernelIdealSheaf

/-!
# The universal property of the quotient of an algebra sheaf by a sheaf of ideals

Let `F` be an algebraic space and `f : A ⟶ C` a morphism of algebra sheaves on `F`. This file
defines the kernel of `f`, a sheaf of ideals of `A`, and proves that `f` factors uniquely through
`A/I` for every sheaf of ideals `I` that `f` kills.

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.kerIdeal`: the kernel ideal of a morphism of algebra sheaves
  on an algebraic space: its sections over an étale chart are the kernel of the morphism on sections
  there.
* `AlgebraicGeometry.Space.AlgebraSheaf.idealQuotientLift`: the factorization through `A/I` of a
  morphism of algebra sheaves which is zero on `I`.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.toIdealQuotient_comp_idealQuotientLift`: the quotient
  morphism `A ⟶ A/I` followed by `idealQuotientLift f I hI` is `f`.
* `AlgebraicGeometry.Space.AlgebraSheaf.idealQuotient_hom_ext`: two morphisms out of `A/I` which
  agree after composition with the quotient morphism are equal.

## References

* [Stacks Project, Tag 082A](https://stacks.math.columbia.edu/tag/082A)
* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

namespace AlgebraSheaf

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### The morphism of sheaves of rings underlying a morphism of algebra sheaves -/

/-- The morphism of sheaves of rings underlying a morphism of algebra sheaves. -/
def ringCatHom {A C : AlgebraSheaf.{u, u} B S hS F hF} (f : A ⟶ C) :
    (sheafCompose (SmallEtale.topology B S hS F)
        (forget₂ CommRingCat.{u} RingCat.{u})).obj A.right ⟶
      (sheafCompose (SmallEtale.topology B S hS F)
        (forget₂ CommRingCat.{u} RingCat.{u})).obj C.right :=
  (sheafCompose (SmallEtale.topology B S hS F)
    (forget₂ CommRingCat.{u} RingCat.{u})).map f.right

/-! ### The kernel ideal -/

/-- The kernel ideal of a morphism of algebra sheaves on an algebraic space: its sections over an
étale chart are the kernel of the morphism on sections there. -/
def kerIdeal {A C : AlgebraSheaf.{u, u} B S hS F hF} (f : A ⟶ C) : A.IdealSheaf :=
  SheafOfModules.kerIdeal.{u, u, u + 1} (ringCatHom f)

/-- A section of `A` over an étale chart lies in the kernel ideal if and only if the morphism kills
it. -/
theorem mem_kerIdeal {A C : AlgebraSheaf.{u, u} B S hS F hF} (f : A ⟶ C)
    (U : (SmallEtale B S hS F)ᵒᵖ) (a : A.right.obj.obj U) :
    a ∈ (kerIdeal f).obj U ↔ (f.right.hom.app U).hom a = 0 :=
  (SheafOfModules.mem_kerIdeal (ringCatHom f) U a).trans RingHom.mem_ker

/-- The morphism is zero on the sections of an ideal contained in its kernel ideal. -/
theorem apply_eq_zero_of_le_kerIdeal {A C : AlgebraSheaf.{u, u} B S hS F hF} (f : A ⟶ C)
    {I : A.IdealSheaf} (hI : I ≤ kerIdeal f) (U : (SmallEtale B S hS F)ᵒᵖ)
    (a : A.right.obj.obj U) (ha : a ∈ I.obj U) :
    (f.right.hom.app U).hom a = 0 :=
  (mem_kerIdeal f U a).1 (SheafOfModules.Submodule.le_iff.1 hI U ha)

/-! ### The universal property of `A/I` -/

section Lift

variable {A C : AlgebraSheaf.{u, u} B S hS F hF} (f : A ⟶ C) (I : A.IdealSheaf)
    (hI : ∀ (U : (SmallEtale B S hS F)ᵒᵖ) (a : A.right.obj.obj U), a ∈ I.obj U →
      (f.right.hom.app U).hom a = 0)

/-- The factorization of `f` through the objectwise quotient `U ↦ A(U)/I(U)`. -/
def idealQuotientPresheafLift :
    DCAG.Sites.quotientPresheaf.{u, u + 1, u} I ⟶ C.right.obj where
  app U := CommRingCat.ofHom
    (Ideal.Quotient.lift (DCAG.Sites.sectionIdeal I U) (f.right.hom.app U).hom
      fun a ha ↦ hI U a ha)
  naturality {U V} g := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ConcreteCategory.congr_hom (f.right.hom.naturality g) a

/-- The objectwise factorization takes the class of a section `a` of `A` to `f a`. -/
@[simp]
theorem idealQuotientPresheafLift_app_mk (U : (SmallEtale B S hS F)ᵒᵖ)
    (a : A.right.obj.obj U) :
    ((idealQuotientPresheafLift f I hI).app U).hom
        (Ideal.Quotient.mk (DCAG.Sites.sectionIdeal I U) a) =
      (f.right.hom.app U).hom a :=
  rfl

/-- The sheafified factorization takes the class of a section `a` of `A` to `f a`. -/
theorem sheafifyLift_toQuotientRingSheaf_apply (U : (SmallEtale B S hS F)ᵒᵖ)
    (a : A.right.obj.obj U) :
    ((sheafifyLift (SmallEtale.topology B S hS F)
          (idealQuotientPresheafLift f I hI) C.right.property).app U).hom
        (((DCAG.Sites.toQuotientRingSheaf.{u, u + 1, u} I).hom.app U).hom a) =
      (f.right.hom.app U).hom a :=
  congrArg
    (fun η : DCAG.Sites.quotientPresheaf.{u, u + 1, u} I ⟶ C.right.obj ↦
      (η.app U).hom ((DCAG.Sites.toQuotientPresheaf.{u, u + 1, u} I).app U a))
    (toSheafify_sheafifyLift (SmallEtale.topology B S hS F)
      (idealQuotientPresheafLift f I hI) C.right.property)

/-- The factorization through `A/I` of a morphism of algebra sheaves which is zero on `I`. -/
def idealQuotientLift : A.idealQuotient I ⟶ C where
  right := ⟨sheafifyLift (SmallEtale.topology B S hS F)
    (idealQuotientPresheafLift f I hI) C.right.property⟩
  comm U r :=
    (sheafifyLift_toQuotientRingSheaf_apply f I hI U (A.algebraMap U r)).trans (f.comm U r)

/-- The underlying morphism of sheaves of rings of `idealQuotientLift f I hI` is the sheafification
of `idealQuotientPresheafLift f I hI`. -/
@[simp]
theorem idealQuotientLift_right :
    (idealQuotientLift f I hI).right =
      ⟨sheafifyLift (SmallEtale.topology B S hS F)
        (idealQuotientPresheafLift f I hI) C.right.property⟩ :=
  rfl

/-- The quotient morphism `A ⟶ A/I` followed by `idealQuotientLift f I hI` is `f`. -/
theorem toIdealQuotient_comp_idealQuotientLift :
    A.toIdealQuotient I ≫ idealQuotientLift f I hI = f := by
  refine Hom.ext (Sheaf.hom_ext ?_)
  ext U : 2
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a ↦ sheafifyLift_toQuotientRingSheaf_apply f I hI U a

end Lift

/-! ### Uniqueness of the factorization -/

/-- Two morphisms out of `A/I` which agree after composition with the quotient morphism are equal.
-/
theorem idealQuotient_hom_ext {A C : AlgebraSheaf.{u, u} B S hS F hF} {I : A.IdealSheaf}
    {g h : A.idealQuotient I ⟶ C}
    (e : A.toIdealQuotient I ≫ g = A.toIdealQuotient I ≫ h) : g = h := by
  refine Hom.ext (Sheaf.hom_ext ?_)
  have key : ∀ (U : (SmallEtale B S hS F)ᵒᵖ) (a : A.right.obj.obj U),
      (g.right.hom.app U).hom
          (((DCAG.Sites.toQuotientRingSheaf.{u, u + 1, u} I).hom.app U).hom a) =
        (h.right.hom.app U).hom
          (((DCAG.Sites.toQuotientRingSheaf.{u, u + 1, u} I).hom.app U).hom a) :=
    fun U a ↦ congrArg (fun k : A ⟶ C ↦ (k.right.hom.app U).hom a) e
  refine sheafify_hom_ext (SmallEtale.topology B S hS F) _ _ C.right.property ?_
  ext U : 2
  apply CommRingCat.hom_ext
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := DCAG.Sites.toQuotientPresheaf_app_surjective.{u, u + 1, u} I U x
  exact key U a

/-! ### The two laws of a system of quotients -/

/-- The factorizations through `A/I` and `A/I'`, for `I ≤ I'`, are compatible with `A/I ⟶ A/I'`. -/
theorem idealQuotientMapOfLE_comp_idealQuotientLift
    {A C : AlgebraSheaf.{u, u} B S hS F hF} (f : A ⟶ C) {I I' : A.IdealSheaf} (h : I ≤ I')
    (hI : ∀ (U : (SmallEtale B S hS F)ᵒᵖ) (a : A.right.obj.obj U), a ∈ I.obj U →
      (f.right.hom.app U).hom a = 0)
    (hI' : ∀ (U : (SmallEtale B S hS F)ᵒᵖ) (a : A.right.obj.obj U), a ∈ I'.obj U →
      (f.right.hom.app U).hom a = 0) :
    idealQuotientMapOfLE h ≫ idealQuotientLift f I' hI' = idealQuotientLift f I hI := by
  refine idealQuotient_hom_ext ?_
  rw [← Category.assoc, toIdealQuotient_comp_idealQuotientMapOfLE,
    toIdealQuotient_comp_idealQuotientLift, toIdealQuotient_comp_idealQuotientLift]

end AlgebraSheaf

end AlgebraicGeometry.Space

end
