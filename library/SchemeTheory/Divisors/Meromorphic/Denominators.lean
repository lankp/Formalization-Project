/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/Denominators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import SchemeTheory.Divisors.Meromorphic.BasicOpenVanishing
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections

/-!
# The ideal of denominators of a meromorphic section

Let `s` be a meromorphic section of a sheaf of modules `L` on a scheme `X`, a global section of
`K_X(L) = L ⊗ K_X`. Its ideal of denominators is the fibre product of `𝒪_X` and `L` over `K_X(L)`.

## Main definitions

* `AlgebraicGeometry.meromorphicSectionSheafAsModule`: `K_X(L)` as an `𝒪_X`-module.
* `AlgebraicGeometry.toMeromorphicSectionSheafAsModule`: the map `L ⟶ K_X(L)`.
* `AlgebraicGeometry.meromorphicSectionMul`: multiplication by `s`, a map `𝒪_X ⟶ K_X(L)`.
* `AlgebraicGeometry.denominatorIdeal`: the ideal of denominators, with its projections
  `denominatorIdealι` and `denominatorIdealMul`.

## Main results

* `AlgebraicGeometry.denominatorIdeal_section_mono`: multiplication by a regular meromorphic
  section is injective on its ideal of denominators.
* `CategoryTheory.SheafOfModules.mono_of_forall_app_injective`,
  `CategoryTheory.SheafOfModules.app_injective_of_mono`: monomorphisms of sheaves of modules are
  the maps injective on sections.

## References

* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
* [Stacks Project, Tag 02P1](https://stacks.math.columbia.edu/tag/02P1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace CategoryTheory.SheafOfModules

/-- A morphism of sheaves of modules is a monomorphism iff it is injective on all sections. -/
private theorem mono_iff_forall_app_injective {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasWeakSheafify J AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    Mono f ↔ ∀ V, Function.Injective ((f.val.app V).hom) := by
  rw [← (SheafOfModules.toSheaf R).mono_map_iff_mono, Sheaf.Hom.mono_iff_presheaf_mono,
    CategoryTheory.NatTrans.mono_iff_mono_app]
  exact forall_congr' fun V ↦
    ConcreteCategory.mono_iff_injective_of_preservesPullback
      (((SheafOfModules.toSheaf R).map f).hom.app V)

/-- A morphism of sheaves of modules which is injective on sections over every object is a
monomorphism. -/
theorem mono_of_forall_app_injective {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasWeakSheafify J AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ V, Function.Injective ((f.val.app V).hom)) : Mono f :=
  (mono_iff_forall_app_injective f).2 h

/-- A monomorphism of sheaves of modules is injective on sections over every object. -/
theorem app_injective_of_mono {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasWeakSheafify J AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} R} {f : M ⟶ N} (hf : Mono f) (V : Cᵒᵖ) :
    Function.Injective ((f.val.app V).hom) :=
  (mono_iff_forall_app_injective f).1 hf V

end CategoryTheory.SheafOfModules

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The morphism of sheaves of rings along which scalars are extended to form the meromorphic
sections of a module: the canonical map `𝒪_X ⟶ K_X`, read in `RingCat`. -/
abbrev toTotalQuotientRingSheaf :
    DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf ⟶
      DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
        X.totalQuotientSheaf :=
  DCAG.Sheaves.RingedToposModules.commRingSheafMap (Opens.grothendieckTopology X)
    X.toTotalQuotientSheaf.hom
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf).property
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.totalQuotientSheaf).property

/-- The sheaf `K_X(L)` of meromorphic sections of `L`, read as a sheaf of `𝒪_X`-modules by
restriction of scalars along `𝒪_X ⟶ K_X`. -/
def meromorphicSectionSheafAsModule
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf)) :
    SheafOfModules.{u} (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.sheaf) :=
  (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
    (meromorphicSectionSheaf X.sheaf L)

/-- The canonical `𝒪_X`-linear map `L ⟶ K_X(L)`. -/
def toMeromorphicSectionSheafAsModule
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf)) :
    L ⟶ meromorphicSectionSheafAsModule X L :=
  (DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction
    (Opens.grothendieckTopology X) X.toTotalQuotientSheaf.hom
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf).property
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.totalQuotientSheaf).property).unit.app L

/-- The sections of `toMeromorphicSectionSheafAsModule` over an open `V`: a section `x` of `L`
is sent to the image of `1 ⊗ x` under the map to the sheafification, where `1` is the unit of
`K_X(V)` and the tensor product is over `𝒪_X(V)`. -/
theorem toMeromorphicSectionSheafAsModule_val_app_apply
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (V : (Opens X)ᵒᵖ) (x : L.val.obj V) :
    ((toMeromorphicSectionSheafAsModule X L).val.app V).hom x =
      letI := (X.toTotalQuotientSheaf.hom.app V).hom.toAlgebra
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings X.toTotalQuotientSheaf.hom).obj
            L.val).presheaf).app V
        ((1 : X.totalQuotientSheaf.obj.obj V) ⊗ₜ[X.sheaf.obj.obj V] x) :=
  DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction_unit_app_val_app_apply
    (Opens.grothendieckTopology X) X.toTotalQuotientSheaf.hom
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf).property
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.totalQuotientSheaf).property L V x

/-- Multiplication by a meromorphic section `s` of `L`, as a map `𝒪_X ⟶ K_X(L)` of sheaves of
`𝒪_X`-modules. -/
def meromorphicSectionMul
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (s : MeromorphicSection X.sheaf L) :
    SheafOfModules.unit (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.sheaf) ⟶
      meromorphicSectionSheafAsModule X L :=
  (meromorphicSectionSheafAsModule X L).unitHomEquiv.symm s

/-- The sheaf of denominators of a meromorphic section, as the fibre product of the structure
sheaf and `L` over `K_X(L)`. Its sections over `V` are the pairs `(f, t)` with `f s = t` in
`K_X(L)(V)`, so the image of its first projection is `{f ∈ 𝒪_X(V) | f s ∈ L(V)}`. -/
@[stacks 02P1 "the ideal sheaf of denominators of `s`", ega "IV 20.2.14" "definition"]
def denominatorIdeal
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (s : MeromorphicSection X.sheaf L) :
    SheafOfModules.{u} (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.sheaf) :=
  pullback (meromorphicSectionMul X L s) (toMeromorphicSectionSheafAsModule X L)

/-- The inclusion of the ideal of denominators in the structure sheaf. -/
def denominatorIdealι
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (s : MeromorphicSection X.sheaf L) :
    denominatorIdeal X L s ⟶
      SheafOfModules.unit (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology
        X) X.sheaf) :=
  pullback.fst _ _

/-- Multiplication by the meromorphic section on its ideal of denominators. -/
def denominatorIdealMul
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (s : MeromorphicSection X.sheaf L) : denominatorIdeal X L s ⟶ L :=
  pullback.snd _ _

/-- On sections over an open set, multiplication by a meromorphic section is the canonical map
from the structure sheaf to the sheaf of total quotient rings followed by multiplication by the
section on meromorphic sections. -/
theorem meromorphicSectionMul_val_app
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (s : MeromorphicSection X.sheaf L) (V : (Opens X)ᵒᵖ)
    (f : (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.sheaf).obj.obj V) :
    ((meromorphicSectionMul X L s).val.app V).hom f
      = (((meromorphicSectionSheaf X.sheaf L).unitHomEquiv.symm s).val.app V).hom
          (((toTotalQuotientRingSheaf X).hom.app V).hom f) := rfl

/-- Multiplication by a regular meromorphic section `s` of `L` embeds the ideal of denominators of
`s` in `L` ([Stacks, Tag 02P0]). -/
@[stacks 02P0 "multiplication is injective"]
theorem denominatorIdeal_section_mono
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (s : MeromorphicSection X.sheaf L)
    (_hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf).property
        L)
    (hs : IsRegularMeromorphicSection X.sheaf L s) :
    Mono (denominatorIdealMul X L s) := by
  have hmul : Mono (meromorphicSectionMul X L s) := by
    refine SheafOfModules.mono_of_forall_app_injective _ fun V a b hab ↦ ?_
    refine toTotalQuotientSheaf_app_injective X V.unop
      (SheafOfModules.app_injective_of_mono hs V ?_)
    exact (meromorphicSectionMul_val_app X L s V a).symm.trans
      (hab.trans (meromorphicSectionMul_val_app X L s V b))
  exact pullback.snd_of_mono

end AlgebraicGeometry
