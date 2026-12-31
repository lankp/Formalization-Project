/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/FreeChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DirectSum.GradedRingEquiv
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Free

/-!
# The sections of `Sym(𝒪_X^{n+1})` form a polynomial ring

For an open `U` of a scheme `X`, the graded ring of homogeneous sections of `Sym(𝒪_X^{n+1})` over
`U` is the polynomial ring in `n + 1` variables over `Γ(X, U)`, graded by degree. The isomorphisms
are compatible with restriction and with the constants.

## Main definitions

* `siteRing`: the ring `Γ(X, U)` of functions, as a value of the presheaf of rings over which
  `PresheafOfModules.symPow` is defined.
* `coordIndex`: the set `{0, …, n}` in the universe `u`.
* `chartBasis`: the standard basis of the sections of `𝒪_X^{n+1}` over an open.
* `chartPieceEquiv`: the isomorphism from the homogeneous polynomials of degree `k` over `Γ(X, U)`
  to the sections of `Sym^k(𝒪_X^{n+1})` over `U`.
* `chartSectionsRingEquiv`: the isomorphism from the polynomial ring in `n + 1` variables over `Γ(X,
  U)` to the ring of homogeneous sections of `Sym(𝒪_X^{n+1})` over `U`.

## Main results

* `resPiece_chartPieceEquiv`: restriction carries the section of a monomial over `V` to the section
  of the same monomial over `U`.
* `resRingHom_chartSectionsRingEquiv_X`: restriction carries the section `Tⱼ` over `V` to the
  section `Tⱼ` over `U`.
* `chartSectionsRingEquiv_C`: the isomorphism with the ring of sections carries the constant
  polynomial `C r` to the image of `r` under the structure homomorphism.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.SymGraded

universe u

variable {X : Scheme.{u}} (n : ℕ)

/-! ### The standard basis -/

/-- The ring `Γ(X, U)` of functions, as a value of the presheaf of rings over which
`PresheafOfModules.symPow` is defined. -/
abbrev siteRing (X : Scheme.{u}) (U : (Opens X.carrier)ᵒᵖ) : RingCat.{u} :=
  ((sheafToPresheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}).obj X.sheaf ⋙
    forget₂ CommRingCat.{u} RingCat.{u}).obj U

/-- The set `{0, …, n}` in the universe `u`. -/
abbrev coordIndex (n : ℕ) : Type u := ULift.{u} (Fin (n + 1))

/-- The sections of `𝒪_X^{n+1}` over `U` form a module over `siteRing X U`. -/
instance moduleSectionsSiteRing (U : (Opens X.carrier)ᵒᵖ) :
    Module ↥(siteRing X U) ↥((freeModule (X := X) (coordIndex n)).val.obj U) :=
  inferInstanceAs (Module ↥(X.ringCatSheaf.obj.obj U)
    ↥((freeModule (X := X) (coordIndex n)).val.obj U))

/-- The sections of an `𝒪_X`-module over `U` form a module over `siteRing X U`. -/
instance moduleModuleSectionsSiteRing (E : X.Modules) (U : X.Opens) :
    Module ↥(siteRing X (op U)) ↥Γ(E, U) := (E.val.obj (op U)).isModule

/-- The standard basis of the sections of `𝒪_X^{n+1}` over an open. -/
def chartBasis (U : (Opens X.carrier)ᵒᵖ) :
    Module.Basis (coordIndex n) ↥(siteRing X U)
      ↥((freeModule (X := X) (coordIndex n)).val.obj U) :=
  DCAG.SheafOfModules.freeCoordBasis X.ringCatSheaf.property U

/-! ### The homogeneous parts -/

/-- The isomorphism from the homogeneous polynomials of degree `k` to the `k`-th symmetric power is
the restriction of the isomorphism of the polynomial ring with the symmetric algebra. -/
theorem coe_symmetricPowerEquivHomogeneousSubmodule_symm (U : (Opens X.carrier)ᵒᵖ) (k : ℕ)
    (z : MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X U) k) :
    (((SymPow.symmetricPowerEquivHomogeneousSubmodule (chartBasis n U) k).symm z :
        SymPow.symmetricPower k ↥(siteRing X U)
          ↥((freeModule (X := X) (coordIndex n)).val.obj U)) :
        SymmetricAlgebra ↥(siteRing X U)
          ↥((freeModule (X := X) (coordIndex n)).val.obj U)) =
      (SymmetricAlgebra.equivMvPolynomial (chartBasis n U)).symm
        (z : MvPolynomial (coordIndex n) ↥(siteRing X U)) := by
  have h := SymPow.coe_symmetricPowerEquivHomogeneousSubmodule_apply (chartBasis n U) k
    ((SymPow.symmetricPowerEquivHomogeneousSubmodule (chartBasis n U) k).symm z)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, AlgEquiv.symm_apply_apply]

/-- The isomorphism from the homogeneous polynomials of degree `k` to the `k`-th symmetric power, as
an equivalence of additive groups, is the restriction of the isomorphism of the polynomial ring with
the symmetric algebra. -/
theorem coe_symmetricPowerEquivHomogeneousSubmodule_symm_toEquiv
    (U : (Opens X.carrier)ᵒᵖ) (k : ℕ)
    (z : MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X U) k) :
    (((SymPow.symmetricPowerEquivHomogeneousSubmodule
          (chartBasis n U) k).symm.toAddEquiv.toEquiv z :
        SymPow.symmetricPower k ↥(siteRing X U)
          ↥((freeModule (X := X) (coordIndex n)).val.obj U)) :
        SymmetricAlgebra ↥(siteRing X U)
          ↥((freeModule (X := X) (coordIndex n)).val.obj U)) =
      (SymmetricAlgebra.equivMvPolynomial (chartBasis n U)).symm
        (z : MvPolynomial (coordIndex n) ↥(siteRing X U)) :=
  coe_symmetricPowerEquivHomogeneousSubmodule_symm n U k z

/-- The isomorphism from the homogeneous polynomials of degree `k` over `Γ(X, U)` to the sections of
`Sym^k(𝒪_X^{n+1})` over `U`. -/
abbrev chartPieceEquiv (U : X.Opens) (k : ℕ) :
    ↥(MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) k) ≃+
      (freeSymGradedAlgebra (X := X) (coordIndex n)).sectionPieces U k :=
  ((SymPow.symmetricPowerEquivHomogeneousSubmodule (chartBasis n (op U)) k).symm.toAddEquiv).trans
    (freePieceEquiv (coordIndex n) k (op U)).toAddEquiv

/-! ### The graded ring of homogeneous sections -/

/-- The isomorphism of graded rings from the direct sum of the homogeneous polynomials to the ring
of homogeneous sections. -/
def chartPieceRingEquiv (U : X.Opens) :
    (⨁ k : ℕ, ↥(MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) k)) ≃+*
      (freeSymGradedAlgebra (X := X) (coordIndex n)).sectionRing U :=
  DirectSum.gradedCongrRingEquiv (fun k : ℕ ↦ chartPieceEquiv n U k)
    (fun i j x y ↦ by
      refine Eq.trans (congrArg (freePieceEquiv (coordIndex n) (i + j) (op U)) ?_)
        (freePieceEquiv_mul (coordIndex n) i j (op U) _ _)
      refine Subtype.ext ?_
      rw [coe_symmetricPowerEquivHomogeneousSubmodule_symm_toEquiv]
      change _ = _ * _
      rw [coe_symmetricPowerEquivHomogeneousSubmodule_symm_toEquiv,
        coe_symmetricPowerEquivHomogeneousSubmodule_symm_toEquiv, SetLike.coe_gMul, map_mul]
      rfl)

/-- The isomorphism from the polynomial ring in `n + 1` variables over `Γ(X, U)` to the ring of
homogeneous sections of `Sym(𝒪_X^{n+1})` over `U`. -/
def chartSectionsRingEquiv (U : X.Opens) :
    MvPolynomial (coordIndex n) ↥(siteRing X (op U)) ≃+*
      (freeSymGradedAlgebra (X := X) (coordIndex n)).sectionRing U :=
  (DirectSum.decomposeRingEquiv
      (MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)))).trans
    (chartPieceRingEquiv n U)

/-- On homogeneous elements of degree `k`, `chartPieceRingEquiv` is `chartPieceEquiv`. -/
theorem chartPieceRingEquiv_of (U : X.Opens) (k : ℕ)
    (z : MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) k) :
    chartPieceRingEquiv n U (DirectSum.of _ k z) =
      DirectSum.of _ k (chartPieceEquiv n U k z) :=
  DirectSum.gradedCongr_of (fun k : ℕ ↦ chartPieceEquiv n U k) k z

/-- The isomorphism `chartSectionsRingEquiv` is `chartPieceRingEquiv` on the homogeneous components
of a polynomial. -/
theorem chartSectionsRingEquiv_apply (U : X.Opens)
    (x : MvPolynomial (coordIndex n) ↥(siteRing X (op U))) :
    chartSectionsRingEquiv n U x =
      chartPieceRingEquiv n U
        (DirectSum.decompose
          (MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U))) x) :=
  rfl

/-- The isomorphism with the ring of sections preserves degrees. -/
theorem chartSectionsRingEquiv_mem_grading (U : X.Opens) {k : ℕ}
    {x : MvPolynomial (coordIndex n) ↥(siteRing X (op U))}
    (hx : x ∈ MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) k) :
    chartSectionsRingEquiv n U x ∈
      (freeSymGradedAlgebra (X := X) (coordIndex n)).grading U k := by
  rw [chartSectionsRingEquiv_apply, DirectSum.decompose_of_mem _ hx, chartPieceRingEquiv_of]
  exact SheafGradedAlgebra.of_mem_grading _ _ _

/-- On a homogeneous polynomial of degree `k`, `chartSectionsRingEquiv` is `chartPieceEquiv`. -/
theorem chartSectionsRingEquiv_coe (U : X.Opens) (k : ℕ)
    (z : MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) k) :
    chartSectionsRingEquiv n U (z : MvPolynomial (coordIndex n) ↥(siteRing X (op U))) =
      DirectSum.of _ k (chartPieceEquiv n U k z) := by
  rw [chartSectionsRingEquiv_apply,
    DirectSum.decompose_coe
      (MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U))) z,
    chartPieceRingEquiv_of]

/-- The inverse of the isomorphism with the ring of sections preserves degrees. -/
theorem chartSectionsRingEquiv_symm_mem (U : X.Opens) {k : ℕ}
    {z : (freeSymGradedAlgebra (X := X) (coordIndex n)).sectionRing U}
    (hz : z ∈ (freeSymGradedAlgebra (X := X) (coordIndex n)).grading U k) :
    (chartSectionsRingEquiv n U).symm z ∈
      MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) k := by
  obtain ⟨y, rfl⟩ := hz
  have h : chartSectionsRingEquiv n U
      ((chartPieceEquiv n U k).symm y : MvPolynomial (coordIndex n) ↥(siteRing X (op U))) =
      DirectSum.of _ k y := by
    rw [chartSectionsRingEquiv_coe]
    exact congrArg (DirectSum.of _ k) ((chartPieceEquiv n U k).apply_symm_apply y)
  rw [← h, (chartSectionsRingEquiv n U).symm_apply_apply]
  exact ((chartPieceEquiv n U k).symm y).2

/-- The isomorphism from the polynomial ring to the ring of sections, as a homomorphism of graded
rings. -/
def chartGradedHom (U : X.Opens) :
    MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) →+*ᵍ
      (freeSymGradedAlgebra (X := X) (coordIndex n)).grading U where
  toRingHom := (chartSectionsRingEquiv n U).toRingHom
  map_mem hx := chartSectionsRingEquiv_mem_grading n U hx

/-- The inverse of `chartGradedHom`, as a homomorphism of graded rings. -/
def chartGradedInv (U : X.Opens) :
    (freeSymGradedAlgebra (X := X) (coordIndex n)).grading U →+*ᵍ
      MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) where
  toRingHom := (chartSectionsRingEquiv n U).symm.toRingHom
  map_mem hz := chartSectionsRingEquiv_symm_mem n U hz

/-- The composite of `chartGradedInv` and `chartGradedHom` is the identity of the ring of sections.
-/
theorem chartGradedHom_comp_inv (U : X.Opens) :
    (chartGradedHom n U).comp (chartGradedInv n U) =
      GradedRingHom.id ((freeSymGradedAlgebra (X := X) (coordIndex n)).grading U) :=
  GradedRingHom.ext fun z ↦ (chartSectionsRingEquiv n U).apply_symm_apply z

/-- The composite of `chartGradedHom` and `chartGradedInv` is the identity of the polynomial ring.
-/
theorem chartGradedInv_comp_hom (U : X.Opens) :
    (chartGradedInv n U).comp (chartGradedHom n U) =
      GradedRingHom.id
        (MvPolynomial.homogeneousSubmodule (coordIndex n) ↥(siteRing X (op U))) :=
  GradedRingHom.ext fun x ↦ (chartSectionsRingEquiv n U).symm_apply_apply x

/-! ### Compatibility with restriction -/

/-- The isomorphism `chartPieceEquiv` carries the basis of monomials of degree `k` to the basis of
monomials of the `k`-th symmetric power. -/
theorem chartPieceEquiv_basisHomogeneousSubmodule (k : ℕ) (U : X.Opens)
    (d : {d : coordIndex n →₀ ℕ | d.degree = k}) :
    chartPieceEquiv n U k
        (MvPolynomial.basisHomogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) k d) =
      freePieceEquiv (coordIndex n) k (op U)
        (DCAG.SheafOfModules.basisSymPowSections X.ringCatSheaf.property k (op U) d) :=
  rfl

/-- Restriction carries the section of a monomial over `V` to the section of the same monomial over
`U`. -/
theorem resPiece_chartPieceEquiv (k : ℕ) {U V : X.Opens} (h : U ≤ V)
    (d : {d : coordIndex n →₀ ℕ | d.degree = k}) :
    (freeSymGradedAlgebra (X := X) (coordIndex n)).resPiece h k
        (chartPieceEquiv n V k
          (MvPolynomial.basisHomogeneousSubmodule (coordIndex n) ↥(siteRing X (op V)) k d)) =
      chartPieceEquiv n U k
        (MvPolynomial.basisHomogeneousSubmodule (coordIndex n) ↥(siteRing X (op U)) k d) :=
  ((congrArg ((freeSymGradedAlgebra (X := X) (coordIndex n)).resPiece h k)
      (chartPieceEquiv_basisHomogeneousSubmodule n k V d)).trans
    (resPiece_freePieceEquiv (coordIndex n) k h _)).trans
      ((congrArg (freePieceEquiv (coordIndex n) k (op U))
        (DCAG.SheafOfModules.basisSymPowSections_map X.ringCatSheaf.property k
          (homOfLE h).op d)).trans (chartPieceEquiv_basisHomogeneousSubmodule n k U d).symm)

/-- Restriction carries the section `Tⱼ` over `V` to the section `Tⱼ` over `U`. -/
theorem resRingHom_chartSectionsRingEquiv_X {U V : X.Opens} (h : U ≤ V) (j : coordIndex n) :
    (freeSymGradedAlgebra (X := X) (coordIndex n)).resRingHom h
        (chartSectionsRingEquiv n V (MvPolynomial.X j)) =
      chartSectionsRingEquiv n U (MvPolynomial.X j) := by
  have hj : (Finsupp.single j 1 : coordIndex n →₀ ℕ).degree = 1 := by simp
  have key : ∀ W : X.Opens,
      (MvPolynomial.basisHomogeneousSubmodule (coordIndex n) ↥(siteRing X (op W)) 1
        ⟨Finsupp.single j 1, hj⟩ : MvPolynomial (coordIndex n) ↥(siteRing X (op W))) =
        MvPolynomial.X j := fun W ↦ by
    rw [MvPolynomial.coe_basisHomogeneousSubmodule_apply]
    simp [MvPolynomial.X]
  rw [← key V, ← key U, chartSectionsRingEquiv_coe, chartSectionsRingEquiv_coe,
    SheafGradedAlgebra.resRingHom_of, resPiece_chartPieceEquiv]

/-! ### Constants -/

/-- In degree zero, the constant polynomial `C r` corresponds to `r` times the unit of the symmetric
algebra. -/
theorem symmetricPowerEquivHomogeneousSubmodule_symm_C (U : X.Opens)
    (r : ↥(siteRing X (op U))) :
    (SymPow.symmetricPowerEquivHomogeneousSubmodule (chartBasis n (op U)) 0).symm
        ⟨MvPolynomial.C r,
          MvPolynomial.C_mem_homogeneousSubmodule_zero (coordIndex n) ↥(siteRing X (op U)) r⟩ =
      r • ((sitePresheafAlgebra (freeModule (X := X) (coordIndex n)).val).one.eval (op U)) :=
  Subtype.ext
    (by rw [SymPow.coe_symmetricPowerEquivHomogeneousSubmodule_symm_C (chartBasis n (op U)) r]; rfl)

/-- In degree zero, `chartPieceEquiv` carries the constant polynomial `C r` to `r` times the unit of
`Sym(𝒪_X^{n+1})`. -/
theorem chartPieceEquiv_zero_C (U : X.Opens) (r : ↥(siteRing X (op U))) :
    chartPieceEquiv n U 0
        ⟨MvPolynomial.C r,
          MvPolynomial.C_mem_homogeneousSubmodule_zero (coordIndex n) ↥(siteRing X (op U)) r⟩ =
      r • (freeSymGradedAlgebra (X := X) (coordIndex n)).one U :=
  (congrArg (freePieceEquiv (coordIndex n) 0 (op U))
      (symmetricPowerEquivHomogeneousSubmodule_symm_C n U r)).trans
    ((freePieceEquiv (coordIndex n) 0 (op U)).map_smul r _)

/-- The isomorphism with the ring of sections carries the constant polynomial `C r` to the image of
`r` under the structure homomorphism. -/
theorem chartSectionsRingEquiv_C (U : X.Opens) (r : ↥(siteRing X (op U))) :
    chartSectionsRingEquiv n U (MvPolynomial.C r) =
      (freeSymGradedAlgebra (X := X) (coordIndex n)).strHom U r :=
  (chartSectionsRingEquiv_coe n U 0
        ⟨MvPolynomial.C r,
          MvPolynomial.C_mem_homogeneousSubmodule_zero (coordIndex n)
            ↥(siteRing X (op U)) r⟩).trans
    (congrArg (DirectSum.of _ 0) (chartPieceEquiv_zero_C n U r))

end DCAG.SymGraded

end
