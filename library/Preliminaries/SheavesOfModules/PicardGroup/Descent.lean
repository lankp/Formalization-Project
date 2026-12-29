/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardGroup/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic

/-!
# Descending triviality of the Picard group along an open cover

Let `X` be a scheme. This file assembles the sheaf-theoretic half of
[Stacks, Tag 0BDA](https://stacks.math.columbia.edu/tag/0BDA): the three ways in which
triviality of `Pic` descends, namely along an isomorphism of schemes, along a two-open cover
whose units split, and along a single open over which regular functions extend.

Everything is phrased through *trivializing sections*. A section `a` of `L` over an open `T` is
said to trivialize `L` there when `c ↦ c ⬝ a|_V` is a bijection `𝒪_X(V) → L(V)` for every open
`V ≤ T`. This is the shape in which the two halves of [Stacks, Tag 0B8M] already speak
(`DCAG.SheafOfModules.isoUnitOver` builds a trivialization from such a section, and
`DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible` produces one locally), and the
whole gluing argument can be run in it: multiplying a trivializing section by a unit again
trivializes, two trivializing sections over one open differ by a unit, and a trivializing
section may be produced from, or turned into, an isomorphism `L ≅ 𝒪`.

## Main results

Over a ringed space, for a sheaf of modules `L`:

* `DCAG.SheafOfModules.exists_bijective_smul_of_iso_unit` and
  `DCAG.SheafOfModules.nonempty_iso_unit_of_bijective_smul_on_cover`: a trivialization of `L`
  is the same thing as a global section of `L` by which multiplication is bijective; for the
  second direction bijectivity on the opens below the members of an open cover suffices.

For a scheme `Y`:

## Implementation notes

**Which `IsInvertible`.** `DCAG.SheafOfModules.IsInvertible` of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/TensorInvertible.lean`, the class
the Picard group
of `library/Preliminaries/SheavesOfModules/PicardGroup/Basic.lean` is built over and the one both
halves of Tag 0B8M speak. The repository also carries the definitionally identical
`AlgebraicGeometry.SheafOfModules.IsInvertible`; nothing here crosses between them.

**Which sheaf of rings.** The ringed-space results are stated over
`structureSheafRing X`, which is `@[reducible]`,
  rather than over
`AlgebraicGeometry.Scheme.ringCatSheaf`. This is not cosmetic: the module structure on
`L.val.obj (op V)` over the sections `Γ(X, V)` of the structure sheaf is found by instance
search through the former and **not** through the latter, so the scalar multiplications that
every statement here is about do not even elaborate in the `ringCatSheaf` spelling. Scheme-level
statements take `L : Y.Modules` and are read at `structureSheafRing Y.toRingedSpace`, which
elaboration accepts.

**The two spellings of a trivialization over an open.** `L.over T ≅ 𝒪|_T` on the localized site
`Over T` and `L.restrict T.ι ≅ 𝒪_T` on the open subscheme are converted into one another by
`DCAG.Modules.overIsoUnitOfRestrictIsoUnit` and
`DCAG.AlgebraicGeometry.ProjInvertibleLocus.restrictIsoUnitOfOverIsoUnit`; neither is
re-derived.

## References

* [Stacks Project, Tag 0BDA](https://stacks.math.columbia.edu/tag/0BDA)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe v u w

namespace DCAG.SheafOfModules

/-! ### Trivializing sections -/

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Multiplication by a global section `s` is bijective on the sections over `A` exactly when
the component at `A` of the morphism `𝒪 ⟶ L` it determines is. -/
theorem bijective_unitHomEquiv_symm_val_app_iff (L : SheafOfModules.{w} R) (s : L.val.sections)
    (A : Cᵒᵖ) :
    Function.Bijective ((L.unitHomEquiv.symm s).val.app A).hom ↔
      Function.Bijective fun c : R.obj.obj A => c • s.eval A := Iff.rfl

end Site

section RingedSpace

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))

/-- A morphism of sheaves of modules that is bijective on the sections over every open contained
in a member of an open cover is bijective on the sections over every open. -/
theorem bijective_app_of_bijective_on_cover
    {M N : SheafOfModules.{u} (structureSheafRing X)} (φ : M ⟶ N)
    {ι : Type*} (W : ι → Opens X.carrier) (hW : IsOpenCover W)
    (hφ : ∀ (i : ι) (V : Opens X.carrier), V ≤ W i → Function.Bijective (φ.val.app (op V)).hom)
    (V : Opens X.carrier) : Function.Bijective (φ.val.app (op V)).hom := by
  have hB : Opens.IsBasis
      (Set.range (Subtype.val : {V : Opens X.carrier | ∃ i, V ≤ W i} → Opens X.carrier)) := by
    rw [Subtype.range_coe_subtype]
    refine Opens.isBasis_iff_nbhd.mpr fun {V x} hx => ?_
    obtain ⟨i, hi⟩ := hW.exists_mem x
    exact ⟨V ⊓ W i, ⟨i, inf_le_right⟩, ⟨hx, hi⟩, inf_le_left⟩
  let F : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨M.val.presheaf, SheafOfModules.isSheaf M⟩
  let G : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨N.val.presheaf, SheafOfModules.isSheaf N⟩
  let ψ : F ⟶ G := ⟨(PresheafOfModules.toPresheaf _).map φ.val⟩
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB
    (fun ⟨V, i, hi⟩ => (ConcreteCategory.isIso_iff_bijective _).mpr (hφ i V hi))
  exact (ConcreteCategory.isIso_iff_bijective
    (((TopCat.Sheaf.forget AddCommGrpCat X.carrier).map ψ).app (op V))).mp inferInstance

/-- **A global section by which multiplication is bijective on an open cover trivializes `L`.**
Bijectivity on all of the opens below a member of the cover is enough, by the sheaf condition. -/
theorem nonempty_iso_unit_of_bijective_smul_on_cover {ι : Type*} (s : L.val.sections)
    (W : ι → Opens X.carrier) (hW : IsOpenCover W)
    (hs : ∀ (i : ι) (V : Opens X.carrier), V ≤ W i →
      Function.Bijective fun c : X.presheaf.obj (op V) => c • s.eval (op V)) :
    Nonempty (L ≅ SheafOfModules.unit (structureSheafRing X)) := by
  have h : IsIso (L.unitHomEquiv.symm s) := by
    refine isIso_of_isIso_val_app _ fun A => ?_
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    exact bijective_app_of_bijective_on_cover (L.unitHomEquiv.symm s) W hW
      (fun i V hV => (bijective_unitHomEquiv_symm_val_app_iff L s (op V)).2 (hs i V hV)) A.unop
  exact ⟨(@asIso _ _ _ _ (L.unitHomEquiv.symm s) h).symm⟩

/-- The restriction of a scalar multiple, with the scalar written as a section of the structure
sheaf rather than of its `RingCat`-valued companion. -/
theorem map_smul_restrict {V W : Opens X.carrier} (h : V ≤ W) (c : X.presheaf.obj (op W))
    (x : L.val.obj (op W)) :
    L.val.map (homOfLE h).op (c • x)
      = (X.presheaf.map (homOfLE h).op c) • L.val.map (homOfLE h).op x :=
  L.val.map_smul _ _ _

/-- Restriction in two steps. -/
theorem map_restrict_comp {P Q R : Opens X.carrier} (hQP : Q ≤ P) (hPR : P ≤ R)
    (a : L.val.obj (op R)) :
    L.val.map (homOfLE hQP).op (L.val.map (homOfLE hPR).op a)
      = L.val.map (homOfLE (hQP.trans hPR)).op a := by
  rw [← L.val.map_comp_apply]
  exact L.val.congr_map_apply (Subsingleton.elim _ _) a

end RingedSpace

end DCAG.SheafOfModules

end
