/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/Subcanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# The big fppf site is subcanonical

Every representable presheaf on a big fppf site is a sheaf.  The inclusion of the site into the
category of schemes is fully faithful and preserves fibre products, so the statement follows from
the one for all schemes, which is in Mathlib.

## Main results

* `CategoryTheory.Precoverage.subcanonical_toGrothendieck_of_fullyFaithful`: subcanonicity passes
  along a fully faithful functor that preserves fibre products.
* `AlgebraicGeometry.BigFppfSite.subcanonical_topology`,
  `AlgebraicGeometry.BigFppfOver.subcanonical_topology`
* `AlgebraicGeometry.BigFppfOver.isSheaf_pullback_yoneda_obj`: a fibre product of a sheaf and a
  representable presheaf over a sheaf is a sheaf.

## References

* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
* [Stacks Project, Tag 03O3](https://stacks.math.columbia.edu/tag/03O3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u₁ u₂ u

namespace CategoryTheory

/-! ### General sites -/

/-- For a fully faithful functor `F`, the canonical map
`yoneda.obj X ⟶ F.op ⋙ yoneda.obj (F.obj X)` of `CategoryTheory.yonedaMap` is an
isomorphism: a morphism `Y ⟶ X` is the same thing as a morphism `F.obj Y ⟶ F.obj X`. -/
noncomputable def Functor.yonedaMapIso {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] (F : C ⥤ D) [F.Full] [F.Faithful] (X : C) :
    yoneda.obj X ≅ F.op ⋙ yoneda.obj (F.obj X) := by
  have (Y : Cᵒᵖ) : IsIso ((yonedaMap F X).app Y) :=
    (isIso_iff_bijective _).2 ⟨F.map_injective, F.map_surjective⟩
  have : IsIso (yonedaMap F X) := NatIso.isIso_of_isIso_app _
  exact asIso (yonedaMap F X)

/-- The forward map of `Functor.yonedaMapIso F X` is `CategoryTheory.yonedaMap F X`. -/
@[simp]
lemma Functor.yonedaMapIso_hom {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (X : C) :
    (F.yonedaMapIso X).hom = yonedaMap F X :=
  rfl

/-- Let `F : C ⥤ D` be a fully faithful functor that preserves fibre products, and `K` a precoverage
on `C` whose covering families become covering for a precoverage `J` on `D` that generates a
subcanonical topology.  If every base change of a `K`-covering family is refined by a `K`-covering
family, then `K` generates a subcanonical topology. -/
theorem Precoverage.subcanonical_toGrothendieck_of_fullyFaithful {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (K : Precoverage C) (J : Precoverage D) (F : C ⥤ D)
    [F.Full] [F.Faithful] [Limits.HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan F]
    [J.toGrothendieck.Subcanonical]
    (hle : K ≤ J.comap F)
    (hrefine : ∀ {X Y : C} (f : Y ⟶ X) (R : Presieve X), R ∈ K X →
      ∃ T ∈ K Y, T.FactorsThruAlong R f) :
    K.toGrothendieck.Subcanonical := by
  let L : Coverage C := { toPrecoverage := K, pullback := @fun _ _ f R hR ↦ hrefine f R hR }
  have hL : L.toGrothendieck = K.toGrothendieck := L.toGrothendieck_toPrecoverage.symm
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun Z ↦ ?_
  rw [← hL, Presieve.isSheaf_coverage]
  intro X R hR
  exact Presieve.isSheafFor_iso (F.yonedaMapIso Z).symm
    ((Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks F (yoneda.obj (F.obj Z)) R).2
      ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (J := J.toGrothendieck) _).isSheafFor_of_mem_precoverage (hle _ hR)))

/-- A fibre product of sheaves, formed in presheaves, is a sheaf. -/
theorem Presheaf.isSheaf_pullback {C : Type u₁} [Category.{v} C] (J : GrothendieckTopology C)
    {A : Type*} [Category A] [Limits.HasPullbacks A] {X Y Z : Cᵒᵖ ⥤ A}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hX : Presheaf.IsSheaf J X)
    (hY : Presheaf.IsSheaf J Y) (hZ : Presheaf.IsSheaf J Z) :
    Presheaf.IsSheaf J (pullback f g) := by
  let f' : (⟨X, hX⟩ : Sheaf J A) ⟶ ⟨Z, hZ⟩ := ObjectProperty.homMk f
  let g' : (⟨Y, hY⟩ : Sheaf J A) ⟶ ⟨Z, hZ⟩ := ObjectProperty.homMk g
  exact (Presheaf.isSheaf_of_iso_iff
    (PreservesPullback.iso (sheafToPresheaf J A) f' g')).mp (Limits.pullback f' g').property

end CategoryTheory

namespace AlgebraicGeometry

namespace BigFppfSite

/-- The base change of a chosen covering family along any morphism of the site is refined by a
chosen covering family. -/
theorem exists_mem_precoverage_factorsThruAlong (B : BigFppfSite.{u}) {X Y : B.Schemes}
    (f : Y ⟶ X) (R : Presieve X) (hR : R ∈ B.precoverage X) :
    ∃ T ∈ B.precoverage Y, T.FactorsThruAlong R f := by
  obtain ⟨E, rfl, hE⟩ := hR
  obtain ⟨P, π₁, π₂, hpb, hcov⟩ := B.isSite.2.2 ⟨X, E⟩ hE Y f
  refine ⟨(⟨E.I₀, P, π₂⟩ : PreZeroHypercover.{u + 1} Y).presieve₀,
    ⟨⟨E.I₀, P, π₂⟩, rfl, hcov⟩, ?_⟩
  rintro Z g ⟨i⟩
  exact ⟨E.X i, π₁ i, E.f i, ⟨i⟩, (hpb i).w⟩

/-- The topology of a big fppf site is subcanonical. -/
instance subcanonical_topology (B : BigFppfSite.{u}) : B.topology.Subcanonical :=
  B.precoverage.subcanonical_toGrothendieck_of_fullyFaithful Scheme.fppfPrecoverage
    B.inclusion (fun _ _ hR ↦ by
      obtain ⟨_, rfl, hE⟩ := hR
      exact hE.1)
    B.exists_mem_precoverage_factorsThruAlong

end BigFppfSite

section Over

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace BigFppfOver

/-- The topology of the big fppf site of a scheme is subcanonical. -/
@[sga "3 IV 4.5.3" "special case"]
instance subcanonical_topology : (BigFppfOver.topology B S hS).Subcanonical :=
  inferInstanceAs (B.topology.over (B.obj hS)).Subcanonical

/-- A representable presheaf on the big fppf site of `S` is a sheaf. -/
theorem isSheaf_yoneda_obj (a : BigFppfOver B S hS) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) (yoneda.obj a) :=
  (isSheaf_iff_isSheaf_of_type _ _).2
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

variable {B S hS}

/-- A fibre product of a sheaf and a representable presheaf over a sheaf, formed in presheaves on
the big fppf site of `S`, is a sheaf. -/
theorem isSheaf_pullback_yoneda_obj {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    {a : BigFppfOver B S hS} (h : yoneda.obj a ⟶ Y)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) (pullback f h) :=
  Presheaf.isSheaf_pullback _ f h hX (isSheaf_yoneda_obj B S hS a) hY

end BigFppfOver

end Over

end AlgebraicGeometry
