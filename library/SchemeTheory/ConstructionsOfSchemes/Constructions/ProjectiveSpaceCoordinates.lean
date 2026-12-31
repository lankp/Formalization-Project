/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceCoordinates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal
public import Preliminaries.CommutativeAlgebra.SymmetricPower.FreePresentation
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.IsIso
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Morphism
public import SchemeTheory.Divisors.ProjRegrading

/-!
# Homogeneous coordinates on the projective space of a module

A basis `v₀, …, vₙ` of a module `V` over a commutative ring `k` gives an isomorphism of the
projective space `𝐏(V) = Proj (Sym_k V)` with `ℙⁿ_k`. If `ψ : V → Γ(X, ℒ)` is such that the sections
`sᵢ = ψ(vᵢ)` generate the invertible module `ℒ`, then the morphism `X ⟶ ℙⁿ_k` of `(ℒ, (s₀, …, sₙ))`
([Stacks, Tag 01ND]) followed by this isomorphism is a morphism `X ⟶ 𝐏(V)`.

## Main definitions

* `AlgebraicGeometry.projectiveSpaceOfModuleIsoProjMvPolynomial`: A basis of `V` indexed by `Fin (n
  + 1)` identifies `𝐏(V)` with `Proj k[T₀, …, Tₙ]`.
* `AlgebraicGeometry.basisProjectiveSpaceOfModuleIso`: A basis of `V` indexed by `Fin (n + 1)` gives
  an isomorphism of `𝐏(V)` with `ℙⁿ_k`, as schemes over `Spec k` ([Stacks, Tag 0FCY]).
* `AlgebraicGeometry.basisProjectiveSpaceIso`: The coordinate isomorphism `ℙⁿ_k ≅ 𝐏(V)` of a basis,
  as an isomorphism of schemes: `AlgebraicGeometry.basisProjectiveSpaceOfModuleIso` with its
  structure morphisms forgotten.
* `AlgebraicGeometry.toProjectiveSpaceOfModule`: The morphism `φ_{ℒ,ψ} : X ⟶ 𝐏(V)` of a linear
  system `ψ : V → Γ(X, ℒ)` that generates the invertible module `ℒ`.

## Main results

* `AlgebraicGeometry.projectiveSpaceOfModuleIsoProjMvPolynomial_hom_comp_toSpecZero`: The
  isomorphism of `𝐏(V)` with `Proj k[T₀, …, Tₙ]` is one over `Spec k`.
* `AlgebraicGeometry.toProjectiveSpaceOfModule_comp_toSpec`: `φ_{ℒ,ψ}` is a morphism of schemes over
  `k`: the coordinate isomorphism is one, and `φ_{(ℒ, (s₀, …, sₙ))}` lies over the structure
  morphism of `X`.

## References

* [Stacks Project, Tag 0FCY](https://stacks.math.columbia.edu/tag/0FCY)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01ND](https://stacks.math.columbia.edu/tag/01ND)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CommRingCat
open DCAG.AlgebraicGeometry.ProjBaseChange DCAG.AlgebraicGeometry.ProjPolyChart

namespace AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k V : Type u} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Module.Basis (Fin (n + 1)) k V)

/-- For a basis of `V`, the irrelevant ideal of `k[T₀, …, Tₙ]` lies in the image of that of `Sym_k
V`. -/
theorem irrelevant_le_map_gradedMvPolynomialHom :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≤
      (HomogeneousIdeal.irrelevant (fun i : ℕ ↦ SymPow.symmetricPower i k V)).map
        (SymPow.gradedMvPolynomialHom b) :=
  DCAG.GradedRegrading.irrelevant_le_map_of_comp_eq_id
    (SymPow.gradedMvPolynomialHom_comp_inv b)

/-- For a basis of `V`, the irrelevant ideal of `Sym_k V` lies in the image of that of `k[T₀, …,
Tₙ]`. -/
theorem irrelevant_le_map_gradedMvPolynomialInv :
    HomogeneousIdeal.irrelevant (fun i : ℕ ↦ SymPow.symmetricPower i k V) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).map
        (SymPow.gradedMvPolynomialInv b) :=
  DCAG.GradedRegrading.irrelevant_le_map_of_comp_eq_id
    (SymPow.gradedMvPolynomialInv_comp_hom b)

/-- A basis of `V` indexed by `Fin (n + 1)` identifies `𝐏(V)` with `Proj k[T₀, …, Tₙ]`. -/
def projectiveSpaceOfModuleIsoProjMvPolynomial :
    projectiveSpaceOfModule k V ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  haveI : IsIso (Proj.map (SymPow.gradedMvPolynomialInv b)
      (irrelevant_le_map_gradedMvPolynomialInv b)) :=
    Proj.isIso_map (irrelevant_le_map_gradedMvPolynomialInv b)
      (irrelevant_le_map_gradedMvPolynomialHom b)
      (SymPow.gradedMvPolynomialHom_comp_inv b) (SymPow.gradedMvPolynomialInv_comp_hom b)
  asIso (Proj.map (SymPow.gradedMvPolynomialInv b)
    (irrelevant_le_map_gradedMvPolynomialInv b))

/-- The forward map of `AlgebraicGeometry.projectiveSpaceOfModuleIsoProjMvPolynomial` is
`Proj.map` of the graded homomorphism `SymPow.gradedMvPolynomialInv b : k[T₀, …, Tₙ] → Sym_k V`
of the basis. -/
@[simp]
theorem projectiveSpaceOfModuleIsoProjMvPolynomial_hom :
    (projectiveSpaceOfModuleIsoProjMvPolynomial b).hom =
      Proj.map (SymPow.gradedMvPolynomialInv b)
        (irrelevant_le_map_gradedMvPolynomialInv b) :=
  rfl

/-- The isomorphism of `k[T₀, …, Tₙ]` with `Sym_k V` given by a basis is compatible with the maps
from `k` to the parts of degree zero. -/
theorem gradedZeroRingHom_gradedMvPolynomialInv_comp_algebraMap :
    (SymPow.gradedMvPolynomialInv b).gradedZeroRingHom.comp
        (algebraMap k ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)) =
      algebraMap k ↥(SymPow.symmetricPower 0 k V) :=
  RingHom.ext fun r ↦ Subtype.ext
    ((SymmetricAlgebra.equivMvPolynomial b).symm.commutes r)

/-- The isomorphism of `𝐏(V)` with `Proj k[T₀, …, Tₙ]` is one over `Spec k`. -/
theorem projectiveSpaceOfModuleIsoProjMvPolynomial_hom_comp_toSpecZero :
    (projectiveSpaceOfModuleIsoProjMvPolynomial b).hom ≫
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
        Spec.map (ofHom (algebraMap k
          ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))) =
      projectiveSpaceOfModuleToSpec k V := by
  rw [projectiveSpaceOfModuleIsoProjMvPolynomial_hom, ← Category.assoc,
    Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp, ← ofHom_comp,
    gradedZeroRingHom_gradedMvPolynomialInv_comp_algebraMap]
  rfl

/-- A basis of `V` indexed by `Fin (n + 1)` gives an isomorphism of `𝐏(V)` with `ℙⁿ_k`, as schemes
over `Spec k` ([Stacks, Tag 0FCY]). -/
def basisProjectiveSpaceOfModuleIso :
    (projectiveSpaceOfModule k V).asOver (Spec (.of k)) ≅
      (projectiveSpaceOverRing n (.of k)).asOver (Spec (.of k)) := by
  letI c := polynomialComparison k n
  letI e := projectiveSpaceOfModuleIsoProjMvPolynomial b ≪≫ c.iso.symm
  letI : HomIsOver e.hom (Spec (.of k)) := by
    refine ⟨?_⟩
    calc
      e.hom ≫ pullback.fst _ _
          = (projectiveSpaceOfModuleIsoProjMvPolynomial b).hom ≫ c.iso.symm.hom ≫
              c.iso.hom ≫ Proj.toSpecZero (polyGrading k n) ≫
              Spec.map (ofHom (algebraMap k ↥(polyGrading k n 0))) := by
            rw [← DCAG.ProjBaseChange.projZeroRingHom'_comp_algebraMap, c.toBase]; rfl
      _ = (projectiveSpaceOfModuleIsoProjMvPolynomial b).hom ≫
            Proj.toSpecZero (polyGrading k n) ≫
            Spec.map (ofHom (algebraMap k ↥(polyGrading k n 0))) := by
            rw [← Category.assoc c.iso.symm.hom, Iso.symm_hom, Iso.inv_hom_id,
              Category.id_comp]
      _ = projectiveSpaceOfModuleToSpec k V :=
            projectiveSpaceOfModuleIsoProjMvPolynomial_hom_comp_toSpecZero b
  exact e.asOver (Spec (.of k))

section GeneratingSystem

open DCAG.ProjectiveFromSections

/-- The coordinate isomorphism `ℙⁿ_k ≅ 𝐏(V)` of a basis, as an isomorphism of schemes:
`AlgebraicGeometry.basisProjectiveSpaceOfModuleIso` with its structure morphisms forgotten. -/
def basisProjectiveSpaceIso :
    projectiveSpaceOverRing n (.of k) ≅ projectiveSpaceOfModule k V :=
  (Over.forget (Spec (.of k))).mapIso (basisProjectiveSpaceOfModuleIso b).symm

/-- The coordinate isomorphism commutes with the two structure morphisms to `Spec k`. -/
theorem basisProjectiveSpaceIso_hom_comp_toSpec :
    (basisProjectiveSpaceIso b).hom ≫ projectiveSpaceOfModuleToSpec k V =
      pullback.fst (terminal.from (Spec (.of k)))
        (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  Over.w (basisProjectiveSpaceOfModuleIso b).inv

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L]
  (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s) (f : X ⟶ Spec (.of k))

/-- The morphism `φ_{ℒ,ψ} : X ⟶ 𝐏(V)` of a linear system `ψ : V → Γ(X, ℒ)` that generates the
invertible module `ℒ`. For a basis `v₀, …, vₙ` of `V` it is the morphism `X ⟶ ℙⁿ_k` of `(ℒ, (ψ(v₀),
…, ψ(vₙ)))` ([Stacks, Tag 01ND]) followed by the isomorphism `ℙⁿ_k ≅ 𝐏(V)` of the basis. -/
def toProjectiveSpaceOfModule : X ⟶ projectiveSpaceOfModule k V :=
  toProjectiveSpaceOver s hs f ≫ (basisProjectiveSpaceIso b).hom

/-- `φ_{ℒ,ψ}` is a morphism of schemes over `k`: the coordinate isomorphism is one, and `φ_{(ℒ, (s₀,
…, sₙ))}` lies over the structure morphism of `X`. -/
theorem toProjectiveSpaceOfModule_comp_toSpec :
    toProjectiveSpaceOfModule b s hs f ≫ projectiveSpaceOfModuleToSpec k V = f := by
  rw [toProjectiveSpaceOfModule, Category.assoc, basisProjectiveSpaceIso_hom_comp_toSpec]
  exact toProjectiveSpaceOver_fst s hs f

end GeneratingSystem

end AlgebraicGeometry
