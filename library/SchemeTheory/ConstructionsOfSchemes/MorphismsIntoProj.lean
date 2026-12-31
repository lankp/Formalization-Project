/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MorphismsIntoProj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Veronese
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.AffineSectionBasis
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# Morphisms into `Proj`

Let `S` be a graded ring, `X = Proj S` and `d` a natural number. The twists `𝒪_X(nd)` are invertible
on the open subscheme `U_d = ⋃_{f ∈ S_d} D₊(f)` of `X`, and their multiplication maps are
isomorphisms there. A morphism `φ : Y ⟶ U_d` pulls the maps `S_{nd} ⟶ Γ(X, 𝒪_X(nd))` back to maps
`S_{nd} ⟶ Γ(Y, φ^* 𝒪_X(nd))`.

## Main definitions

* `DCAG.AlgebraicGeometry.MorphismsIntoProj.psiPullbackHom`: the map `S_{nd} ⟶ Γ(Y, φ^* 𝒪_X(nd))`.

## Main results

* `DCAG.AlgebraicGeometry.MorphismsIntoProj.isGoodOpen_degreeOpen`: every `𝒪_X(nd)` is invertible on
  `U_d`, and every multiplication map `𝒪_X(nd) ⊗ 𝒪_X(md) ⟶ 𝒪_X((n+m)d)` is an isomorphism there.

## References

* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01N7](https://stacks.math.columbia.edu/tag/01N7)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01MV](https://stacks.math.columbia.edu/tag/01MV)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections

namespace DCAG.AlgebraicGeometry.MorphismsIntoProj

universe u w

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A]
  [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-! ### The open `U_d` -/

/-- The standard open of a homogeneous element of degree `d` lies in `U_d`. -/
theorem basicOpen_le_degreeOpen {d : ℕ} (f : 𝒜 d) :
    AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A) ≤ degreeOpen 𝒜 d :=
  AlgebraicGeometry.Proj.basicOpen_le_degreeOpen 𝒜 f.2

/-- The open `U_d` lies in the open `W_d` ([Stacks, Tag 01MU]), the largest one on which the twists
by multiples of `d` are invertible and multiply isomorphically. -/
theorem degreeOpen_le_whereInvertible (d : ℕ) :
    degreeOpen 𝒜 d ≤ ProjInvertibleLocus.whereInvertible 𝒜 d := by
  rw [GoodOpenClose.whereInvertible_eq_iSup_basicOpen_mul 𝒜 d]
  refine iSup_le fun f ↦ ?_
  let f' : 𝒜 (0 + d) := ⟨(f : A), by simp⟩
  let g : 𝒜 0 := ⟨1, SetLike.one_mem_graded 𝒜⟩
  calc
    AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)
        = AlgebraicGeometry.Proj.basicOpen 𝒜 ((f' : A) * (g : A)) := by simp [f', g]
    _ ≤ ⨆ (e : ℕ) (x : 𝒜 (e + d)) (y : 𝒜 e),
        AlgebraicGeometry.Proj.basicOpen 𝒜 ((x : A) * (y : A)) :=
      le_iSup_of_le 0 <| le_iSup_of_le f' <| le_iSup_of_le g le_rfl

/-- Every twist `𝒪_X(nd)` is invertible on `U_d`, and every multiplication map between two such
twists is an isomorphism there. -/
theorem isGoodOpen_degreeOpen (d : ℕ) :
    ProjInvertibleLocus.IsGoodOpen 𝒜 d (degreeOpen 𝒜 d) :=
  (GoodOpenClose.isGoodOpen_iff_le_whereInvertible 𝒜 d _).mpr
    (degreeOpen_le_whereInvertible 𝒜 d)

/-- The restriction of `𝒪_X(nd)` to `U_d` is an invertible sheaf. -/
theorem isInvertible_pullback_twistingSheaf_degreeOpen (d : ℕ) (n : ℤ) :
    SheafOfModules.IsInvertible (degreeOpen 𝒜 d).toScheme.presheaf
      (degreeOpen 𝒜 d).toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (degreeOpen 𝒜 d).ι).obj
        (twistingSheaf 𝒜 ((d : ℤ) * n))) :=
  (isGoodOpen_degreeOpen 𝒜 d).1 n

/-! ### The pullback of the canonical graded map -/

section Pullback

variable {Y : Scheme.{u}} {d : ℕ}

/-- A morphism into `U_d` as a morphism into `Proj S`. It is an abbreviation so that instances for
the composite apply. -/
abbrev toProj (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) : Y ⟶ AlgebraicGeometry.Proj 𝒜 :=
  φ ≫ (degreeOpen 𝒜 d).ι

/-- The pullback `φ^* 𝒪_X(m)` of a twist along a morphism to `U_d`. It is an abbreviation so that
the instances for pullbacks apply. -/
abbrev pullbackTwist (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (m : ℤ) : Y.Modules :=
  (Scheme.Modules.pullback (toProj 𝒜 φ)).obj (twistingSheaf 𝒜 m)

/-- The map `S_{nd} ⟶ Γ(Y, φ^* 𝒪_X(nd))`: an element of degree `nd` goes to the pullback of the
global section of `𝒪_X(nd)` that it defines. -/
def psiPullbackHom (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (n : ℕ) :
    𝒜 (n * d) →+ (pullbackTwist 𝒜 φ ((n * d : ℕ) : ℤ)).val.obj (op (⊤ : Y.Opens)) :=
  AddMonoidHom.mk'
    (fun a ↦ pullbackSectionHom (toProj 𝒜 φ) (twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)) ⊤ ⊤
      (by simp) (degreeSection 𝒜 (n * d) a))
    (fun a b ↦ by
      rw [show degreeSection 𝒜 (n * d) (a + b) =
          degreeSection 𝒜 (n * d) a + degreeSection 𝒜 (n * d) b from
        map_add (degreeSectionHom 𝒜 (n * d)) a b]
      exact map_add _ _ _)

end Pullback

end DCAG.AlgebraicGeometry.MorphismsIntoProj

end
