/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymSectionsBaseChange/SectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SymSectionsBaseChange.Unit
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing

/-!
# The graded ring of sections of `Sym(E)` over an affine open is a symmetric algebra

Let `X` be a scheme, `E` a quasi-coherent `𝒪_X`-module and `V` an affine open of `X`. Then

`Γ(V, Sym(E)) ≅ Sym_{Γ(X, V)}(Γ(E, V))`

as graded rings, where the left-hand side is the graded ring
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.sectionRing` of
`DCAG.SymGraded.schemeSheafGradedAlgebra E`, from which the relative `Proj` is built. For an open
that is not affine there is no such isomorphism in general.

## Main definitions

* `DCAG.SymGraded.AffinePieces.gradedSectionsRingEquiv`: the isomorphisms in each degree, assembled:
  `(⨁ n : ℕ, Sym^n_{Γ(X, V)}(Γ(E, V))) ≃+* Γ(V, Sym(E))`.
* `DCAG.SymGraded.AffinePieces.symSectionRingEquiv`: the ring isomorphism
  `Γ(V, Sym(E)) ≅ Sym_{Γ(X, V)}(Γ(E, V))`.

## Main results

* `DCAG.SymGraded.AffinePieces.pieceSectionsEquiv_mul` and `pieceSectionsEquiv_one`: the
  isomorphisms in each degree are multiplicative and unital.
* `DCAG.SymGraded.AffinePieces.symSectionRingEquiv_of`: on the summand of degree `n` the isomorphism
  is the inverse of the sheafification unit, followed by the inclusion of `Sym^n` into `Sym`.
* `DCAG.SymGraded.AffinePieces.mem_symmetricPower_symSectionRingEquiv`: a section is homogeneous of
  degree `n` exactly when its image lies in `Sym^n_{Γ(X, V)}(Γ(E, V))`.

## Implementation notes

The map is built out of the direct sum `⨁ n : ℕ, Sym^n_{Γ(X, V)}(Γ(E, V))` with
`DirectSum.toSemiring`, which needs the products of homogeneous elements only.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open scoped DirectSum

namespace DCAG.SymGraded.AffinePieces

universe u

variable {X : Scheme.{u}} (E : X.Modules) {V : X.Opens} (hV : IsAffineOpen V)

/-! ### Multiplicativity of the sheafification unit -/

variable (hqc : IsQuasicoherentPieces E)

/-- **The sheafification unit is multiplicative.** This is
`DCAG.GradedAlgebra.sheafifyMul_unit` at the sectionwise symmetric algebra: the product of two
unit-images is the unit-image of the product. -/
theorem pieceSectionsEquiv_mul [E.IsQuasicoherent] (i j : ℤ)
    (x : gradedPiece (R := Γ(X, V)) Γ(E, V) i) (y : gradedPiece (R := Γ(X, V)) Γ(E, V) j) :
    ((schemeSheafGradedAlgebra E hqc).mul i j).app V
        (pieceSectionsEquiv E hV i x) (pieceSectionsEquiv E hV j y) =
      pieceSectionsEquiv E hV (i + j) (symMulₗ Γ(E, V) i j x y) :=
  (sitePresheafAlgebra E.val).sheafifyMul_unit (𝟙 X.ringCatSheaf.obj) i j (op V) x y

/-- **The sheafification unit carries the unit to the unit.** -/
theorem pieceSectionsEquiv_one [E.IsQuasicoherent] :
    (schemeSheafGradedAlgebra E hqc).one V =
      pieceSectionsEquiv E hV ((0 : ℕ) : ℤ) (oneG Γ(E, V)) :=
  (sitePresheafAlgebra E.val).sheafify_one_eval (𝟙 X.ringCatSheaf.obj) (op V)

/-! ### The graded ring of sections -/

/-- The forward map of `DCAG.SymGraded.AffinePieces.gradedSectionsRingEquiv`: on the degree-`n`
summand, the sheafification unit. -/
def ofGradedSections [E.IsQuasicoherent] :
    (⨁ n : ℕ, SymPow.symmetricPower n Γ(X, V) Γ(E, V)) →+
      (schemeSheafGradedAlgebra E hqc).sectionRing V :=
  DirectSum.toAddMonoid fun n =>
    (DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces V) n).comp
      (pieceSectionsEquiv E hV (n : ℤ)).toAddMonoidHom

/-- The backward map, on the degree-`n` summand the inverse of the sheafification unit. -/
def toGradedSections [E.IsQuasicoherent] :
    (schemeSheafGradedAlgebra E hqc).sectionRing V →+
      ⨁ n : ℕ, SymPow.symmetricPower n Γ(X, V) Γ(E, V) :=
  DirectSum.toAddMonoid fun n =>
    (DirectSum.of (fun n : ℕ => SymPow.symmetricPower n Γ(X, V) Γ(E, V)) n).comp
      (pieceSectionsEquiv E hV (n : ℤ)).symm.toAddMonoidHom

/-- On the degree-`n` summand, `ofGradedSections` is the degree-`n` `pieceSectionsEquiv`. -/
@[simp]
theorem ofGradedSections_of [E.IsQuasicoherent] (n : ℕ)
    (x : SymPow.symmetricPower n Γ(X, V) Γ(E, V)) :
    ofGradedSections E hV hqc
        (DirectSum.of (fun n : ℕ => SymPow.symmetricPower n Γ(X, V) Γ(E, V)) n x) =
      DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces V) n
        (pieceSectionsEquiv E hV (n : ℤ) x) :=
  DirectSum.toAddMonoid_of
    (fun n : ℕ =>
      (DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces V) n).comp
        (pieceSectionsEquiv E hV (n : ℤ)).toAddMonoidHom) n x

/-- On the degree-`n` summand, `toGradedSections` is the inverse of the degree-`n`
`pieceSectionsEquiv`. -/
@[simp]
theorem toGradedSections_of [E.IsQuasicoherent] (n : ℕ)
    (x : (schemeSheafGradedAlgebra E hqc).sectionPieces V n) :
    toGradedSections E hV hqc
        (DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces V) n x) =
      DirectSum.of (fun n : ℕ => SymPow.symmetricPower n Γ(X, V) Γ(E, V)) n
        ((pieceSectionsEquiv E hV (n : ℤ)).symm x) :=
  DirectSum.toAddMonoid_of
    (fun n : ℕ =>
      (DirectSum.of (fun n : ℕ => SymPow.symmetricPower n Γ(X, V) Γ(E, V)) n).comp
        (pieceSectionsEquiv E hV (n : ℤ)).symm.toAddMonoidHom) n x

/-- **The degreewise identification, assembled over the degrees and multiplicatively.** The
external direct sum of the symmetric powers of `Γ(E, V)` is the graded ring of sections of
`Sym(E)` over `V`. -/
def gradedSectionsAddEquiv [E.IsQuasicoherent] :
    (⨁ n : ℕ, SymPow.symmetricPower n Γ(X, V) Γ(E, V)) ≃+
      (schemeSheafGradedAlgebra E hqc).sectionRing V where
  toFun := ofGradedSections E hV hqc
  invFun := toGradedSections E hV hqc
  left_inv := fun x => DFunLike.congr_fun
    (show (toGradedSections E hV hqc).comp (ofGradedSections E hV hqc) = AddMonoidHom.id _ from by
      refine DirectSum.addHom_ext fun n x => ?_
      exact ((congrArg (toGradedSections E hV hqc)
          (ofGradedSections_of E hV hqc n x)).trans
        (toGradedSections_of E hV hqc n _)).trans
          (congrArg _ ((pieceSectionsEquiv E hV (n : ℤ)).symm_apply_apply x))) x
  right_inv := fun x => DFunLike.congr_fun
    (show (ofGradedSections E hV hqc).comp (toGradedSections E hV hqc) = AddMonoidHom.id _ from by
      refine DirectSum.addHom_ext fun n x => ?_
      exact ((congrArg (ofGradedSections E hV hqc)
          (toGradedSections_of E hV hqc n x)).trans
        (ofGradedSections_of E hV hqc n _)).trans
          (congrArg _ ((pieceSectionsEquiv E hV (n : ℤ)).apply_symm_apply x))) x
  map_add' x y := map_add (ofGradedSections E hV hqc) x y

/-- The degreewise identification as a **ring** homomorphism, by `DirectSum.toSemiring`: a family
of additive maps that carries the graded unit to the unit and the graded product of two
homogeneous elements to the product is a ring homomorphism out of the direct sum. -/
def ofGradedSectionsRingHom [E.IsQuasicoherent] :
    (⨁ n : ℕ, SymPow.symmetricPower n Γ(X, V) Γ(E, V)) →+*
      (schemeSheafGradedAlgebra E hqc).sectionRing V :=
  DirectSum.toSemiring
    (fun n => (DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces V) n).comp
      (pieceSectionsEquiv E hV (n : ℤ)).toAddMonoidHom)
    (by
      refine Eq.symm ((DirectSum.one_def
        ((schemeSheafGradedAlgebra E hqc).sectionPieces V)).trans ?_)
      exact congrArg _ (pieceSectionsEquiv_one E hV hqc))
    (fun {i j} a b => by
      refine Eq.symm ((DirectSum.of_mul_of
        (A := (schemeSheafGradedAlgebra E hqc).sectionPieces V)
        (pieceSectionsEquiv E hV (i : ℤ) a) (pieceSectionsEquiv E hV (j : ℤ) b)).trans ?_)
      refine DirectSum.of_eq_of_gradedMonoid_eq
        ((schemeSheafGradedAlgebra E hqc).gradedMonoid_ext V rfl (heq_of_eq ?_))
      refine ((schemeSheafGradedAlgebra E hqc).gMul_def V
        (pieceSectionsEquiv E hV (i : ℤ) a) (pieceSectionsEquiv E hV (j : ℤ) b)).trans ?_
      exact (pieceSectionsEquiv_mul E hV hqc (i : ℤ) (j : ℤ) a b).trans rfl)

/-- The degreewise identification is multiplicative. -/
theorem ofGradedSections_mul [E.IsQuasicoherent]
    (x y : ⨁ n : ℕ, SymPow.symmetricPower n Γ(X, V) Γ(E, V)) :
    ofGradedSections E hV hqc (x * y) =
      ofGradedSections E hV hqc x * ofGradedSections E hV hqc y :=
  map_mul (ofGradedSectionsRingHom E hV hqc) x y

/-- The degreewise identification as a ring isomorphism. -/
def gradedSectionsRingEquiv [E.IsQuasicoherent] :
    (⨁ n : ℕ, SymPow.symmetricPower n Γ(X, V) Γ(E, V)) ≃+*
      (schemeSheafGradedAlgebra E hqc).sectionRing V :=
  { gradedSectionsAddEquiv E hV hqc with
    map_mul' := ofGradedSections_mul E hV hqc }

/-- **`Γ(V, Sym(E))` is the symmetric algebra of `Γ(E, V)` over `Γ(X, V)`**, for `V` an affine
open and `E` a quasi-coherent module: the graded ring of sections of `Sym(E)` over `V` is the
symmetric algebra of the sections of `E` over `V`. -/
def symSectionRingEquiv [E.IsQuasicoherent] :
    (schemeSheafGradedAlgebra E hqc).sectionRing V ≃+*
      SymmetricAlgebra Γ(X, V) Γ(E, V) :=
  (gradedSectionsRingEquiv E hV hqc).symm.trans
    (DirectSum.decomposeRingEquiv
      (fun n : ℕ => SymPow.symmetricPower n Γ(X, V) Γ(E, V))).symm

/-- The isomorphism, unfolded: the inverse of the degreewise identification followed by the
decomposition of the symmetric algebra into its symmetric powers. -/
theorem symSectionRingEquiv_apply [E.IsQuasicoherent]
    (x : (schemeSheafGradedAlgebra E hqc).sectionRing V) :
    symSectionRingEquiv E hV hqc x =
      (DirectSum.decomposeRingEquiv
        (fun n : ℕ => SymPow.symmetricPower n Γ(X, V) Γ(E, V))).symm
          (toGradedSections E hV hqc x) := rfl

/-- **The characterizing equation**: on the degree-`n` summand the isomorphism is the inverse of
the sheafification unit, followed by the inclusion of `Sym^n` into `Sym`. -/
theorem symSectionRingEquiv_of [E.IsQuasicoherent] (n : ℕ)
    (x : (schemeSheafGradedAlgebra E hqc).sectionPieces V n) :
    symSectionRingEquiv E hV hqc
        (DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces V) n x) =
      ((pieceSectionsEquiv E hV (n : ℤ)).symm x : SymmetricAlgebra Γ(X, V) Γ(E, V)) := by
  rw [symSectionRingEquiv_apply, toGradedSections_of]
  exact DirectSum.decompose_symm_of _ _

/-- **The isomorphism respects the grading**: a section of `Sym(E)` over `V` is homogeneous of
degree `n` exactly when its image lies in the `n`-th symmetric power. So this is an isomorphism
of **graded** rings and not merely of rings. -/
theorem mem_symmetricPower_symSectionRingEquiv [E.IsQuasicoherent] (n : ℕ)
    (x : (schemeSheafGradedAlgebra E hqc).sectionRing V) :
    symSectionRingEquiv E hV hqc x ∈ SymPow.symmetricPower n Γ(X, V) Γ(E, V) ↔
      x ∈ (schemeSheafGradedAlgebra E hqc).grading V n := by
  refine ⟨fun hx => ⟨pieceSectionsEquiv E hV (n : ℤ) ⟨_, hx⟩,
    (symSectionRingEquiv E hV hqc).injective <| (symSectionRingEquiv_of E hV hqc n _).trans <|
      congrArg _ ((pieceSectionsEquiv E hV (n : ℤ)).symm_apply_apply ⟨_, hx⟩)⟩, ?_⟩
  rintro ⟨y, rfl⟩
  rw [symSectionRingEquiv_of]
  exact ((pieceSectionsEquiv E hV (n : ℤ)).symm y).2

end DCAG.SymGraded.AffinePieces

end
