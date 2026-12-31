/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularIdealSheaf/Immersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.Divisors.Regular

/-!
# Regular immersions

An immersion `i : Z ⟶ X` is a closed immersion into the open subscheme `i.coborderRange`, the
largest open in which its image is closed. The regularity conditions on `i` are those on the
defining ideal sheaf of this closed immersion.

## Main definitions

* `kernelSubmodule`: the kernel of a map of sheaves of modules as a submodule.
* `definingIdealOfHom`: the kernel of `𝒪_U ⟶ j_* 𝒪_Z` for a morphism `j : Z ⟶ U`.
* `definingIdeal`: the defining ideal sheaf of an immersion.
* `IsRegularImmersion`, `IsKoszulRegularImmersion`, `IsH1RegularImmersion`,
  `IsQuasiRegularImmersion`: the four conditions.

## Main results

* `mem_definingIdealOfHom`: the sections of the defining ideal are those that vanish on `Z`.

## References

* [Stacks Project, Definition 31.21.4 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
* [Stacks Project, Definition 31.21.2 (Tag 063D)](https://stacks.math.columbia.edu/tag/063D)
* [Stacks Project, Lemma 31.21.3 (Tag 063E)](https://stacks.math.columbia.edu/tag/063E)
* [SGA 6, Exposé VII, Definition 1.4]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.QuasiRegular
open DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

section Kernel

/-- The kernel of a morphism of sheaves of modules, as a submodule sheaf of its source. -/
def kernelSubmodule {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (f : M ⟶ N) : M.Submodule where
  toSubmodule :=
    { obj U := LinearMap.ker (f.val.app U).hom
      map {U V} g := by
        intro s hs
        change f.val.app V (M.val.map g s) = 0
        rw [PresheafOfModules.naturality_apply, show f.val.app U s = 0 from hs]
        exact map_zero _ }
  isSheaf := by
    intro U s hs
    change f.val.app U s = 0
    have hN : Presieve.IsSheaf J (N.val.presheaf ⋙ forget AddCommGrpCat.{u}) :=
      (isSheaf_iff_isSheaf_of_type J _).mp
        (GrothendieckTopology.HasSheafCompose.isSheaf _ N.isSheaf)
    refine (hN _ hs).isSeparatedFor.ext fun V g hg ↦ ?_
    change N.val.map g.op (f.val.app U s) = N.val.map g.op 0
    rw [← PresheafOfModules.naturality_apply, map_zero]
    exact hg

/-- The composite of the inclusion of `kernelSubmodule f` with `f` is zero. -/
theorem kernelSubmodule_condition {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    (kernelSubmodule f).ι ≫ f = 0 := by
  ext U x
  exact x.property

/-- The factorization through `kernelSubmodule f` of a homomorphism `g` with `g ≫ f = 0`. -/
def kernelSubmoduleLift {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N L : SheafOfModules.{u} R} (f : M ⟶ N) (g : L ⟶ M) (hg : g ≫ f = 0) :
    L ⟶ (kernelSubmodule f).toSheafOfModules where
  val :=
    { app := fun U => ModuleCat.ofHom ((g.val.app U).hom.codRestrict _ (fun x =>
        congrArg (fun k : L ⟶ N => k.val.app U x) hg))
      naturality := fun {U V} h => by
        ext x
        exact Subtype.ext (PresheafOfModules.naturality_apply g.val h x) }

/-- The factorization through `kernelSubmodule f` composed with the inclusion is the
given homomorphism. -/
theorem kernelSubmoduleLift_ι {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N L : SheafOfModules.{u} R} (f : M ⟶ N) (g : L ⟶ M) (hg : g ≫ f = 0) :
    kernelSubmoduleLift f g hg ≫ (kernelSubmodule f).ι = g := rfl

/-- The isomorphism of `kernelSubmodule f` with the kernel of `f`. -/
noncomputable def kernelSubmoduleIso {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    (kernelSubmodule f).toSheafOfModules ≅ kernel f where
  hom := kernel.lift f (kernelSubmodule f).ι (kernelSubmodule_condition f)
  inv := kernelSubmoduleLift f (kernel.ι f) (kernel.condition f)
  hom_inv_id := by
    apply (cancel_mono (kernelSubmodule f).ι).mp
    simp only [Category.assoc, kernelSubmoduleLift_ι, kernel.lift_ι, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι f)).mp
    simp only [Category.assoc, kernel.lift_ι, kernelSubmoduleLift_ι, Category.id_comp]

end Kernel

section DefiningIdeal

/-- The *defining ideal sheaf* of a morphism of schemes `j : Z ⟶ U`: the sections of `O_U` that
vanish in `j_* O_Z`. -/
noncomputable abbrev definingIdealOfHom {Z U : Scheme.{u}} (j : Z ⟶ U) :
    (structureSheafModule U.toLocallyRingedSpace.toRingedSpace).Submodule :=
  kernelSubmodule
    (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom j.toLRSHom.toShHom))

/-- A section lies in the defining ideal sheaf of `j` exactly when its image in the pushforward
structure sheaf vanishes. -/
theorem mem_definingIdealOfHom {Z U : Scheme.{u}} (j : Z ⟶ U)
    (V : Opens U.toLocallyRingedSpace.toRingedSpace)
    (s : (structureSheafModule U.toLocallyRingedSpace.toRingedSpace).val.obj (op V)) :
    s ∈ (definingIdealOfHom j).obj (op V) ↔
      (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom j.toLRSHom.toShHom)).val.app (op V) s = 0 :=
  Iff.rfl

/-- That sectionwise kernel description determines the defining ideal sheaf of `j`: any ideal
subsheaf of `O_U` whose sections are cut out by vanishing in `j_* O_Z` equals it. -/
theorem eq_definingIdealOfHom_of_mem_iff {Z U : Scheme.{u}} (j : Z ⟶ U)
    (J : (structureSheafModule U.toLocallyRingedSpace.toRingedSpace).Submodule)
    (h : ∀ (V : Opens U.toLocallyRingedSpace.toRingedSpace)
      (s : (structureSheafModule U.toLocallyRingedSpace.toRingedSpace).val.obj (op V)),
      s ∈ J.obj (op V) ↔
        (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom j.toLRSHom.toShHom)).val.app (op V) s = 0) :
    J = definingIdealOfHom j := by
  refine SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun V ↦
    Submodule.ext fun s ↦ ?_)
  exact (h V.unop s).trans (mem_definingIdealOfHom j V.unop s).symm

/-- The *defining ideal sheaf* of an immersion `i : Z ⟶ X`: that of the closed immersion
`i.liftCoborder` into the open subscheme `i.coborderRange`. -/
noncomputable abbrev definingIdeal {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i] :
    (structureSheafModule
      i.coborderRange.toScheme.toLocallyRingedSpace.toRingedSpace).Submodule :=
  definingIdealOfHom i.liftCoborder

end DefiningIdeal

section CanonicalOpen

/-- If the immersion `i : Z ⟶ X` factors through an open `U ⊆ X` as a closed immersion, then `U ≤
i.coborderRange`. -/
theorem le_coborderRange_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (j : Z ⟶ U.toScheme) [IsClosedImmersion j] (hij : j ≫ U.ι = i) :
    U ≤ i.coborderRange := by
  have hrange : Set.range i.base = U.ι.base '' Set.range j.base := by
    rw [← hij, Scheme.Hom.comp_base]
    simp [Set.range_comp]
  have hpre : U.ι.base ⁻¹' closure (Set.range i.base) = Set.range j.base := by
    rw [(U.ι.isOpenEmbedding.isOpenMap).preimage_closure_eq_closure_preimage
      U.ι.base.hom.continuous, hrange,
      Set.preimage_image_eq _ U.ι.isOpenEmbedding.injective,
      j.isClosedEmbedding.isClosed_range.closure_eq]
  intro x hx
  change x ∈ coborder (Set.range i.base)
  rw [mem_coborder_iff_imp]
  intro hxc
  obtain ⟨y, rfl⟩ : x ∈ Set.range U.ι.base := by rwa [U.range_ι]
  exact hrange ▸ Set.mem_image_of_mem _ (hpre ▸ hxc)

end CanonicalOpen

section Immersions

variable {Z X : Scheme.{u}}

/-- The immersion `i` is regular when the defining ideal sheaf of its canonical closed factor is a
regular ideal sheaf. -/
@[stacks 063J "part (1): regular immersion"]
def IsRegularImmersion (i : Z ⟶ X) [IsImmersion i] : Prop :=
  IsRegularIdealSheaf i.coborderRange.toScheme.toLocallyRingedSpace.toRingedSpace
    (definingIdeal i)

/-- The immersion `i` is Koszul-regular when the defining ideal sheaf of its canonical closed factor
is a Koszul-regular ideal sheaf. -/
@[stacks 063J "part (2): Koszul-regular immersion", sga "6 VII 1.4" "regular immersion"]
def IsKoszulRegularImmersion (i : Z ⟶ X) [IsImmersion i] : Prop :=
  IsKoszulRegularIdealSheaf i.coborderRange.toScheme.toLocallyRingedSpace.toRingedSpace
    (definingIdeal i)

/-- The immersion `i` is `H₁`-regular when the defining ideal sheaf of its canonical closed factor
is an `H₁`-regular ideal sheaf. -/
@[stacks 063J "part (3): H₁-regular immersion"]
def IsH1RegularImmersion (i : Z ⟶ X) [IsImmersion i] : Prop :=
  IsH1RegularIdealSheaf i.coborderRange.toScheme.toLocallyRingedSpace.toRingedSpace
    (definingIdeal i)

/-- The immersion `i` is quasi-regular when the defining ideal sheaf of its canonical closed factor
is a quasi-regular ideal sheaf. -/
@[stacks 063J "part (4): quasi-regular immersion", ega "IV 16.9.2" "quasi-regular"]
def IsQuasiRegularImmersion (i : Z ⟶ X) [IsImmersion i] : Prop :=
  IsQuasiRegularIdealSheaf i.coborderRange.toScheme.toLocallyRingedSpace.toRingedSpace
    (definingIdeal i)

variable (i : Z ⟶ X) [IsImmersion i]
  (J : (structureSheafModule
    i.coborderRange.toScheme.toLocallyRingedSpace.toRingedSpace).Submodule)
  (hJ : J = definingIdeal i)

include hJ

/-- Koszul-regularity of an immersion may be read off any identified defining ideal sheaf. -/
theorem isKoszulRegularImmersion_iff :
    IsKoszulRegularImmersion i ↔
      IsKoszulRegularIdealSheaf
        i.coborderRange.toScheme.toLocallyRingedSpace.toRingedSpace J := by
  subst hJ
  rfl

end Immersions

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
