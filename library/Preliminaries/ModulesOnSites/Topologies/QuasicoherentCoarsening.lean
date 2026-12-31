/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentCoarsening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# Quasi-coherence and the comparison of two topologies

Let `J' ≤ J` be two topologies on a category and `R` a sheaf of rings for `J`. A sheaf of
`R`-modules for `J` is a sheaf of modules for `J'`.

## Main definitions

* `SheafOfModules.ofLE`: this functor, which is fully faithful.
* `SheafOfModules.sheafifyOfLE`: its left adjoint, sheafification for `J`.

## Main results

* `SheafOfModules.IsQuasicoherentOnSite.of_coarser`: a sheaf of modules that is quasi-coherent for
  `J'` is quasi-coherent for `J`.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 0EM8](https://stacks.math.columbia.edu/tag/0EM8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t

namespace CategoryTheory

namespace Limits

/-- Reindexing a coproduct cofan along an isomorphism of the constant family. -/
noncomputable def isColimitCofanMkOfIso {C : Type u} [Category.{v} C] {I : Type t}
    {X Y P : C} (e : X ≅ Y) (ι : I → (Y ⟶ P)) (h : IsColimit (Cofan.mk P ι)) :
    IsColimit (Cofan.mk P (fun i ↦ e.hom ≫ ι i)) := by
  refine Cofan.IsColimit.mk _
    (fun s ↦ Cofan.IsColimit.desc h (fun i ↦ e.inv ≫ s.inj i)) ?_ ?_
  · intro s i
    have hi : ι i ≫ Cofan.IsColimit.desc h (fun i ↦ e.inv ≫ s.inj i) = e.inv ≫ s.inj i :=
      Cofan.IsColimit.fac h _ i
    simp [hi]
  · intro s f hf
    refine Cofan.IsColimit.hom_ext h _ _ fun i ↦ ?_
    rw [Cofan.IsColimit.fac]
    simpa using congrArg (fun k ↦ e.inv ≫ k) (hf i)

end Limits

namespace Sheaf

variable {C : Type u} [Category.{v} C] {J J' : GrothendieckTopology C}
  {A : Type*} [Category A]

/-- A sheaf for a topology is a sheaf for any coarser topology, with the same underlying
presheaf. -/
def ofLE (h : J' ≤ J) (F : Sheaf J A) : Sheaf J' A :=
  ⟨F.obj, F.property.of_le h⟩

/-- The underlying presheaf of `CategoryTheory.Sheaf.ofLE h F` is that of `F`. -/
@[simp] theorem ofLE_obj (h : J' ≤ J) (F : Sheaf J A) : (F.ofLE h).obj = F.obj := rfl

end Sheaf

end CategoryTheory

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J J' : GrothendieckTopology C}

section

variable (h : J' ≤ J) (R : Sheaf J RingCat.{r})

/-- A sheaf of modules for a topology, read as a sheaf of modules for a coarser topology.  The
underlying presheaf of modules is unchanged. -/
def ofLE : SheafOfModules.{m} R ⥤ SheafOfModules.{m} (R.ofLE h) where
  obj M := ⟨M.val, M.isSheaf.of_le h⟩
  map f := ⟨f.val⟩

/-- The underlying presheaf of modules of `(SheafOfModules.ofLE h R).obj M` is that of `M`. -/
@[simp] theorem ofLE_obj_val (M : SheafOfModules.{m} R) :
    ((ofLE.{u, v, r, m} h R).obj M).val = M.val := rfl

/-- The underlying morphism of `(SheafOfModules.ofLE h R).map f` is that of `f`. -/
@[simp] theorem ofLE_map_val {M N : SheafOfModules.{m} R} (f : M ⟶ N) :
    ((ofLE.{u, v, r, m} h R).map f).val = f.val := rfl

/-- `SheafOfModules.ofLE` is fully faithful. -/
def fullyFaithfulOfLE : (ofLE.{u, v, r, m} h R).FullyFaithful where
  preimage f := ⟨f.val⟩

/-- `SheafOfModules.ofLE` is full. -/
instance : (ofLE.{u, v, r, m} h R).Full := (fullyFaithfulOfLE h R).full

/-- `SheafOfModules.ofLE` is faithful. -/
instance : (ofLE.{u, v, r, m} h R).Faithful := (fullyFaithfulOfLE h R).faithful

/-- The functor from sheaves of modules for the coarser topology to presheaves of modules over `R`.
-/
def forgetOfLE : SheafOfModules.{m} (R.ofLE h) ⥤ PresheafOfModules.{m} R.obj where
  obj M := M.val
  map f := f.val

/-- `SheafOfModules.forgetOfLE` is fully faithful. -/
def fullyFaithfulForgetOfLE : (forgetOfLE.{u, v, r, m} h R).FullyFaithful where
  preimage f := ⟨f⟩

end

section

variable (h : J' ≤ J) (R : Sheaf J RingCat.{r})
  [J.WEqualsLocallyBijective AddCommGrpCat.{m}] [HasWeakSheafify J AddCommGrpCat.{m}]

/-- The `J`-sheafification of a sheaf of modules for the coarser topology `J'`. -/
noncomputable def sheafifyOfLE :
    SheafOfModules.{m} (R.ofLE h) ⥤ SheafOfModules.{m} R :=
  forgetOfLE h R ⋙ PresheafOfModules.sheafification (𝟙 R.obj)

/-- Sheafifying for the finer topology is left adjoint to reading a sheaf of modules for the
coarser topology. -/
noncomputable def sheafifyOfLEAdjunction :
    sheafifyOfLE.{u, v, r, m} h R ⊣ ofLE.{u, v, r, m} h R :=
  Adjunction.restrictFullyFaithful
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj))
    (fullyFaithfulForgetOfLE h R)
    (Functor.FullyFaithful.id _)
    (Iso.refl (forgetOfLE.{u, v, r, m} h R ⋙ PresheafOfModules.sheafification (𝟙 R.obj)))
    (Iso.refl (forget.{m} R))

/-- `SheafOfModules.sheafifyOfLE` is a left adjoint. -/
instance : (sheafifyOfLE.{u, v, r, m} h R).IsLeftAdjoint :=
  (sheafifyOfLEAdjunction h R).isLeftAdjoint

/-- The counit of `SheafOfModules.sheafifyOfLEAdjunction` is an isomorphism: a sheaf of modules for
the finer topology is its own `J`-sheafification. -/
noncomputable def sheafifyOfLEObjOfLEIso (M : SheafOfModules.{m} R) :
    (sheafifyOfLE.{u, v, r, m} h R).obj ((ofLE.{u, v, r, m} h R).obj M) ≅ M :=
  asIso ((sheafifyOfLEAdjunction h R).counit.app M)

end

/-- A functor between categories of sheaves of modules on one category carries a global presentation
of `F` to one of its image, if it preserves colimits and zero morphisms and sends the structure
sheaf to the structure sheaf. -/
theorem HasGlobalPresentation.of_functor {J J' : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} {S : Sheaf J' RingCat.{r}}
    {M : SheafOfModules.{m} S} {N : SheafOfModules.{m} R}
    (H : SheafOfModules.{max u v r m} S ⥤ SheafOfModules.{max u v r m} R)
    [PreservesColimitsOfSize.{max u v r m, max u v r m} H] [H.PreservesZeroMorphisms]
    (e : uliftForPresentation.{u, v, r, r, max u v m} (unit R) ≅
      H.obj (uliftForPresentation.{u, v, r, r, max u v m} (unit S)))
    (eM : H.obj (uliftForPresentation.{u, v, r, m, max u v r} M) ≅
      uliftForPresentation.{u, v, r, m, max u v r} N)
    (hM : M.HasGlobalPresentation) : N.HasGlobalPresentation := by
  obtain ⟨I, K, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, hc⟩ := hM
  have hab' : H.map a ≫ H.map b ≫ eM.hom = 0 := by
    rw [← Category.assoc, ← H.map_comp, hab, H.map_zero, zero_comp]
  refine ⟨I, K, H.obj P, H.obj Q,
    fun i ↦ e.hom ≫ H.map (ι i), fun i ↦ e.hom ≫ H.map (κ i), ?_, ?_,
    H.map a, H.map b ≫ eM.hom, hab', ?_⟩
  iterate 2 exact ⟨isColimitCofanMkOfIso e _ ((isColimitMapCoconeCofanMkEquiv H _ _)
      (isColimitOfPreserves H (by assumption)))⟩
  · exact ⟨((isColimitMapCoconeCoforkEquiv' H hab)
      (isColimitOfPreserves H hc.some)).ofIsoColimit (Cofork.ext eM (by rfl))⟩

section

variable {h : J' ≤ J} {R : Sheaf J RingCat.{r}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v r m}]
  [HasWeakSheafify J AddCommGrpCat.{max u v r m}]

/-- A global presentation for a coarser topology is a global presentation for a finer one. -/
theorem HasGlobalPresentation.of_coarser {M : SheafOfModules.{m} R}
    (hM : ((ofLE.{u, v, r, m} h R).obj M).HasGlobalPresentation) : M.HasGlobalPresentation := by
  exact HasGlobalPresentation.of_functor (M := (ofLE.{u, v, r, m} h R).obj M) (N := M)
    (sheafifyOfLE.{u, v, r, max u v r m} h R)
    (sheafifyOfLEObjOfLEIso.{u, v, r, max u v r m} h R
      (uliftForPresentation.{u, v, r, r, max u v m} (unit R))).symm
    (sheafifyOfLEObjOfLEIso.{u, v, r, max u v r m} h R
      (uliftForPresentation.{u, v, r, m, max u v r} M)) hM

end

/-- A sheaf of modules that is quasi-coherent for the coarser topology is quasi-coherent for the
finer one. -/
theorem IsQuasicoherentOnSite.of_coarser {h : J' ≤ J} {R : Sheaf J RingCat.{r}}
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v r m}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{max u v r m}]
    {M : SheafOfModules.{m} R}
    (hM : ((ofLE.{u, v, r, m} h R).obj M).IsQuasicoherentOnSite) : M.IsQuasicoherentOnSite where
  locally_hasGlobalPresentation U := by
    obtain ⟨I, V, f, hcover, hpresentation⟩ := hM.locally_hasGlobalPresentation U
    exact ⟨I, V, f, h _ hcover, fun i ↦
      HasGlobalPresentation.of_coarser (h := GrothendieckTopology.over_mono h (V i))
        (hpresentation i)⟩

end SheafOfModules

end
