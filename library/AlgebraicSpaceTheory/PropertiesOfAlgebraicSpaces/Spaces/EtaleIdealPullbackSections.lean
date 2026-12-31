/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleIdealPullbackSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangePasting
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice
public import Preliminaries.ModulesOnSites.IdealSubsheafLocal
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The inverse-image ideal along an étale morphism is the restricted ideal

Let `φ : W ⟶ X` be an étale representable morphism of algebraic spaces over a scheme `S` and let
`𝓙 ⊆ 𝒪_X` be a sheaf of ideals on the small étale site of `X`. An étale chart `V` of `W` is by
composition an étale chart `φ ∘ V` of `X`, with the same underlying scheme, so that
`𝒪_W(V) = 𝒪_X(φ ∘ V)`.

## Main definitions

* `AlgebraicGeometry.Space.etaleIdealRestrict`: the sheaf of ideals of `𝒪_W` whose sections over a
  chart `V` are the sections of `𝓙` over `φ ∘ V`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X W : AlgebraicSpaces B S hS} (φ : W ⟶ X) (hφ : IsEtale B S hS φ.hom)

/-- The restriction of a sheaf of ideals along an étale morphism. For an étale `φ : W ⟶ X` and a
sheaf of ideals `𝓙 ⊆ 𝒪_X`, the sheaf of ideals of `𝒪_W` whose sections over a chart `V` of `W` are
the sections of `𝓙` over the composite chart `φ ∘ V`. -/
def etaleIdealRestrict
    (J : (SheafOfModules.unit (smallEtaleRingSheaf B S hS X.1 X.2)).Submodule) :
    (SheafOfModules.unit (smallEtaleRingSheaf B S hS W.1 W.2)).Submodule where
  obj V :=
    { carrier := {x | x ∈ J.obj (op ((smallEtalePostcomp B S hS φ hφ).obj V.unop))}
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂
      smul_mem' := fun c _ h ↦ Submodule.smul_mem _ c h }
  map {V V'} f := fun _ hx ↦ J.map_mem ((smallEtalePostcomp B S hS φ hφ).map f.unop).op hx
  isSheaf := by
    rintro ⟨V⟩ s hs
    refine J.isSheaf (X := op ((smallEtalePostcomp B S hS φ hφ).obj V)) s ?_
    refine (SmallEtale.topology B S hS X.1).superset_covering ?_
      ((SmallEtale.coverPreserving_smallEtalePostcomp B S hS φ hφ).cover_preserve hs)
    rintro T w ⟨V', h, w', hh, rfl⟩
    have h' := J.map_mem w'.op hh
    change (SheafOfModules.unit (smallEtaleRingSheaf B S hS X.1 X.2)).val.map
      (w' ≫ (smallEtalePostcomp B S hS φ hφ).map h).op s ∈ J.obj (op T)
    have e := PresheafOfModules.map_comp_apply
      (SheafOfModules.unit (smallEtaleRingSheaf B S hS X.1 X.2)).val
      ((smallEtalePostcomp B S hS φ hφ).map h).op w'.op s
    rw [op_comp]
    exact e ▸ h'

/-- The ideal of sections of the restricted ideal over a chart `V` is the ideal of sections of `𝓙`
over `φ ∘ V`. -/
theorem chartSectionsIdeal_etaleIdealRestrict
    (J : (SheafOfModules.unit (smallEtaleRingSheaf B S hS X.1 X.2)).Submodule)
    (V : SmallEtale B S hS W.1) :
    chartSectionsIdeal B S hS W (etaleIdealRestrict B S hS φ hφ J) V =
      chartSectionsIdeal B S hS X J ((smallEtalePostcomp B S hS φ hφ).obj V) := rfl

end AlgebraicGeometry.Space
