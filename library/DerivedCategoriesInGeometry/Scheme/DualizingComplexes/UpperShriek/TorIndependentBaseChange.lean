/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/TorIndependentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Preliminaries.Tags.StacksAttribute

/-!
# Tor-independent base change for the algebraic upper shriek functor

Let `φ : R → A` be of finite type, let `R → R'` be arbitrary and let `A` and `R'` be Tor
independent over `R`.  This file constructs the natural transformation
`φ^!(K) ⊗_A^L A' ⟶ (φ')^!(K ⊗_R^L R')` for `φ' : R' → A' = R' ⊗_R A`, where the two derived
tensor products are read at arbitrary left-derived models of extension of scalars, and proves it
invertible when `φ` is perfect, given the projection-formula compatibility of [stacks 0E2A].

## Main results

* `Dualizing.torIndependent_mvPolynomialBaseChange` — Tor independence of `A` and `R'` over `R`
  lifts to Tor independence of `A` and `R'[x_1, …, x_n]` over `R[x_1, …, x_n]`.

## Implementation notes

The construction follows [stacks 0BZN] with flatness of `R → R'` removed: the base-change map for
derived Hom of [stacks 0E29] is applied to the square `P, A, P', A'` of a presentation
`P = R[x_1, …, x_n] ↠ A`, and the identification `(K ⊗_R^L P) ⊗_P^L P' = (K ⊗_R^L R') ⊗_{R'}^L P'`
of [stacks 08YU] is obtained from uniqueness of left adjoints.  Without flatness the three derived
tensor products are no longer computed degreewise, so `Dualizing.flatDerivedExtension` is replaced
by arbitrary models: the two occurring in the statement are arguments, and the two internal ones
are `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral`.  Tor independence of
the square `P, A, P'` is no longer automatic either, and is supplied by
`Dualizing.torIndependent_mvPolynomialBaseChange`.

Transporting the base-change map along the ring isomorphism `A ⊗_P P' ≅ R' ⊗_R A` is done by
uniqueness of adjoints, using `DCAG.DerivedRingIso.adjRestrictScalarsOfInv` and
`DCAG.DerivedInverseLimit.derivedRestrictScalarsComp`.

`ModuleCat.extendScalars` and the comparison target of a total derived extension of scalars are
made `implicit_reducible` where they are unfolded, the first to compare the two module structures
on `P ⊗_R M`, the second because `TotalDerivedExtensionScalars.comparison` is typed by
`extensionOfScalarsComplexGeneral` while [stacks 0E29] expects it unfolded.

Everything is stated for an arbitrary presentation rather than for one chosen by
`Classical.choice`, so nothing here depends on [stacks 0BZJ]; the Noetherian hypotheses of the
source are not needed for the map and are omitted.  Perfectness of `φ` is omitted from the map,
which the source uses it only for, and appears on the invertibility statement, where it is read
at the presentation: `A` is asked to be a perfect module over the polynomial algebra `P` of `p`.
The module universe is the ring universe.

Invertibility is reduced, as in the source, to [stacks 0BZP] at the square `P, A, P', A ⊗_P P'`
of the presentation: the base-change map is that morphism of [stacks 0E29] conjugated by
isomorphisms of functors and whiskered, so it is invertible as soon as that morphism is.  The
same reduction at the flat square is
`Dualizing.PolynomialPresentation.isIso_upperShriekFlatBaseChange_app` of [stacks 0BZN], and the
two differ only in which case of the invertibility criterion they appeal to — the perfect case
here, which has no boundedness hypothesis on `K`, so the conclusion is an isomorphism of functors
rather than one object at a time.

### The statement of [stacks 0BZR]

The invertibility statement here is read at the module universe of the rings and carries the
hypothesis `Dualizing.KFlatAlgebraActionEq`, the form of the projection-formula compatibility of
[stacks 0E2A] it was first proved under.  [stacks 0BZR] itself, at every module universe and with
no such hypothesis, is
`Dualizing.PolynomialPresentation.nonempty_upperShriekFunctor_comp_iso_of_torIndependent` in
`StacksFrontier.RingTheory.Dualizing.UpperShriek.TorIndependentBaseChangeIso`.

## References

* [Stacks Project, Tag 0BZR](https://stacks.math.columbia.edu/tag/0BZR)
* [Stacks Project, Tag 0BZP](https://stacks.math.columbia.edu/tag/0BZP)
* [Stacks Project, Tag 0E29](https://stacks.math.columbia.edu/tag/0E29)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

section TorIndependence

attribute [local implicit_reducible] ModuleCat.ExtendScalars.obj' ModuleCat.extendScalars

/-- Extension of scalars along `R → P` of an `R`-module, as a `P`-module tensor product. -/
def extendScalarsObjIso
    {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars (algebraMap R P)).obj M ≅
      ModuleCat.of P (TensorProduct R P M) := by
  have : SMulCommClass R P ((ModuleCat.restrictScalars (algebraMap R P)).obj
      (ModuleCat.of P P)) := ⟨fun r p q ↦ mul_left_comm (algebraMap R P r) p q⟩
  let e : (ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P P) ≃ₗ[R] P :=
    { AddEquiv.refl P with
      map_smul' := fun r p ↦ (Algebra.smul_def (R := R) (A := P) r p).symm }
  let e' : (ModuleCat.extendScalars (algebraMap R P)).obj M ≃+ TensorProduct R P M :=
    (TensorProduct.congr e (LinearEquiv.refl R M)).toAddEquiv
  let l : (ModuleCat.extendScalars (algebraMap R P)).obj M ≃ₗ[P] TensorProduct R P M :=
    { e' with
      map_smul' := by
        intro p z
        induction z using TensorProduct.inductionOn with
        | tmul q m => rfl
        | add x y hx hy =>
            calc
              e' (p • (x + y)) = e' (p • x + p • y) := congrArg e' (smul_add p x y)
              _ = e' (p • x) + e' (p • y) := e'.map_add _ _
              _ = p • e' x + p • e' y := congrArg₂ (· + ·) hx hy
              _ = p • (e' x + e' y) := (smul_add p (e' x) (e' y)).symm
              _ = p • e' (x + y) := congrArg (p • ·) (e'.map_add x y).symm }
  exact l.toModuleIso

/-- Extension of scalars along `R → R[x_1, …, x_n]` carries an `R`-algebra `S` to
`S[x_1, …, x_n]`. -/
private def polynomialBaseChangeModuleIso
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) : letI :=
      (MvPolynomial.map (σ := Fin n) (algebraMap R S)).toAlgebra
      (ModuleCat.extendScalars (algebraMap R (MvPolynomial (Fin n) R))).obj
        (ModuleCat.of R S) ≅
      ModuleCat.of (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) := by
  letI := (MvPolynomial.map (σ := Fin n) (algebraMap R S)).toAlgebra
  let P := MvPolynomial (Fin n) R
  let e := (Algebra.TensorProduct.comm R P S).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R S).toRingEquiv
  let le : P ⊗[R] S ≃ₗ[P] MvPolynomial (Fin n) S :=
    { e.toAddEquiv with
      map_smul' := by
        intro p z
        induction z using TensorProduct.inductionOn with
        | tmul q s =>
            change e ((p * q) ⊗ₜ[R] s) = _
            have hp : algebraMap P (MvPolynomial (Fin n) S) p =
                MvPolynomial.map (algebraMap R S) p := rfl
            dsimp [e]
            rw [MvPolynomial.algebraTensorAlgEquiv_tmul,
              MvPolynomial.algebraTensorAlgEquiv_tmul, map_mul]
            simp only [Algebra.smul_def]
            ac_rfl
        | add x y hx hy =>
            calc
              e (p • (x + y)) = e (p • x + p • y) := congrArg e (smul_add p x y)
              _ = e (p • x) + e (p • y) := e.map_add _ _
              _ = p • e x + p • e y := congrArg₂ (· + ·) hx hy
              _ = p • (e x + e y) := (smul_add p (e x) (e y)).symm
              _ = p • e (x + y) := congrArg (p • ·) (e.map_add x y).symm }
  exact extendScalarsObjIso (ModuleCat.of R S) ≪≫ le.toModuleIso

/-- Restricting `A ⊗_R M` from `P` to `R` is tensoring the restriction of `A` with `M`. -/
private def restrictTensorObjIso
    {R P A : Type u} [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
    (M : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P (A ⊗[R] M)) ≅
      (tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
        (ModuleCat.of P A))).obj M := by
  let eA : (ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A) ≃ₗ[R] A :=
    { toFun := fun a => (a : A)
      invFun := fun a => (a : (ModuleCat.restrictScalars (algebraMap R P)).obj
        (ModuleCat.of P A))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r a
        exact IsScalarTower.algebraMap_smul P r (show A from a) }
  let X := (ModuleCat.restrictScalars (algebraMap R P)).obj
    (ModuleCat.of P (A ⊗[R] M))
  let e₀ : X ≃ₗ[R] ModuleCat.of R (A ⊗[R] M) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r z
        induction z using TensorProduct.inductionOn with
        | tmul a m =>
            change ((algebraMap R P r) • a) ⊗ₜ[R] m = (r • a) ⊗ₜ[R] m
            rw [IsScalarTower.algebraMap_smul P r a]
        | add x y hx hy =>
            change (algebraMap R P r) • (x + y) = r • (x + y)
            rw [smul_add, smul_add]
            exact congrArg₂ (fun x y => x + y) hx hy }
  let e₁ : ModuleCat.of R (A ⊗[R] M) ≃ₗ[R]
      (tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
        (ModuleCat.of P A))).obj M :=
    (TensorProduct.congr eA.symm (LinearEquiv.refl R M))
  exact (e₀.trans e₁).toModuleIso

/-- Cancelling the polynomial factor: `A ⊗_P (P ⊗_R M)`, restricted to `R`, is `A ⊗_R M`,
naturally in the `R`-module `M`. -/
private def cancelPolynomialBaseChangeNatIso
    {R P A : Type u} [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A] :
    ModuleCat.extendScalars (algebraMap R P) ⋙ tensorLeft (ModuleCat.of P A) ⋙
      ModuleCat.restrictScalars (algebraMap R P) ≅
      tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A)) := by
  refine NatIso.ofComponents (fun M ↦ ((ModuleCat.restrictScalars (algebraMap R P)).mapIso
      ((tensorLeft (ModuleCat.of P A)).mapIso (extendScalarsObjIso M))) ≪≫
    ((ModuleCat.restrictScalars (algebraMap R P)).mapIso
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R P P A M).toModuleIso) ≪≫
    restrictTensorObjIso M) ?_
  intro M N f
  apply ModuleCat.hom_ext
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
      induction m using TensorProduct.inductionOn with
      | tmul p x => rfl
      | add x y hx hy =>
          rw [TensorProduct.tmul_add]
          exact (map_add _ _ _).trans
            ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  | add x y hx hy =>
      exact (map_add _ x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- Tor independence of `A` and `S` over `R` lifts along a polynomial extension: `A`, made an
algebra over `P = R[x_1, …, x_n]` by any `R`-algebra map `α`, is Tor independent from
`S[x_1, …, x_n]` over `P`.  Extending a projective resolution of `S` along the flat map `R → P`
resolves `S[x_1, …, x_n]`, and tensoring with `A` over `P` cancels the polynomial factor. -/
theorem torIndependent_mvPolynomialBaseChange
    {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] (n : ℕ)
    (α : MvPolynomial (Fin n) R →ₐ[R] A)
    (h : TorIndependent R A S) :
    letI : Algebra (MvPolynomial (Fin n) R) A := α.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) :=
      (MvPolynomial.map (algebraMap R S)).toAlgebra
    TorIndependent (MvPolynomial (Fin n) R) A (MvPolynomial (Fin n) S) := by
  let : Algebra (MvPolynomial (Fin n) R) A := α.toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) :=
    (MvPolynomial.map (algebraMap R S)).toAlgebra
  rw [torIndependent_iff_isZero_tor] at h ⊢
  intro i hi
  let P := MvPolynomial (Fin n) R
  let P' := MvPolynomial (Fin n) S
  let F := ModuleCat.extendScalars (algebraMap R P)
  let : PreservesFiniteLimits F :=
    extendScalars_preservesFiniteLimits_of_flat'.{u, u}
      (algebraMap R P) (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R P))
  let Q₀ := projectiveResolution (ModuleCat.of R S)
  let Q := F.mapProjectiveResolution Q₀
  let eS : F.obj (ModuleCat.of R S) ≅ ModuleCat.of P P' :=
    polynomialBaseChangeModuleIso n
  let eTor := ((Tor (ModuleCat P) i).obj (ModuleCat.of P A)).mapIso eS
  refine IsZero.of_iso ?_ eTor.symm
  let eQ := Q.isoLeftDerivedObj (tensorLeft (ModuleCat.of P A)) i
  refine IsZero.of_iso ?_ eQ
  rw [ModuleCat.isZero_iff_subsingleton]
  let eA : (ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A) ≅
      ModuleCat.of R A := ({
        toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r a ↦
          IsScalarTower.algebraMap_smul P r (show A from a) } :
          ((ModuleCat.restrictScalars (algebraMap R P)).obj
            (ModuleCat.of P A)) ≃ₗ[R] A).toModuleIso
  have hz : IsZero (((tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
      (ModuleCat.of P A))).leftDerived i).obj (ModuleCat.of R S)) :=
    IsZero.of_iso (h i hi) (((Tor (ModuleCat R) i).mapIso eA).app (ModuleCat.of R S))
  have hz₀ : IsZero
      ((((tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
        (ModuleCat.of P A))).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          Q₀.complex).homology i) :=
    hz.of_iso (Q₀.isoLeftDerivedObj
      (tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A))) i).symm
  let G := ModuleCat.restrictScalars (algebraMap R P)
  let C := ((tensorLeft (ModuleCat.of P A)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj Q.complex
  have e₀ : G.obj (C.homology i) ≅
      (((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj C).homology i) :=
    (ShortComplex.mapHomologyIso (C.sc i) G).symm ≪≫
      HomologicalComplex.homologyMapIso
        (Iso.refl ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj C)) i
  let e₁ := HomologicalComplex.homologyMapIso
    ((NatIso.mapHomologicalComplex
      (cancelPolynomialBaseChangeNatIso (R := R) (P := P) (A := A))
      (ComplexShape.down ℕ)).app Q₀.complex) i
  change Subsingleton (G.obj (C.homology i))
  exact ModuleCat.isZero_iff_subsingleton.mp ((hz₀.of_iso e₁).of_iso e₀)

end TorIndependence

section Construction

variable {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}

variable {R' : Type u} [CommRing R'] [Algebra R A] [Algebra R R']

attribute [local implicit_reducible] extensionOfScalarsComplexGeneral
  extensionOfScalarsComplex

/-- Derived extension of scalars along `e ∘ g` for `e` a ring isomorphism of the target: it is
derived extension along `g` followed by derived restriction along `e⁻¹`.  Both are left adjoint
to derived restriction along `e ∘ g`. -/
def derivedExtensionRingEquivRight
    {B C C' : Type u} [CommRing B] [CommRing C] [CommRing C']
    (g : B →+* C) (e : C ≃+* C')
    (F : DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} C))
    (cmpF : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, u} g).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (ldF : F.IsLeftDerivedFunctor cmpF
      (HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ)))
    {g' : B →+* C'} (w : e.toRingHom.comp g = g')
    (G : DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} C'))
    (cmpG : DerivedCategory.Q ⋙ G ⟶
      (ModuleCat.extendScalars.{u, u, u} g').mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (ldG : G.IsLeftDerivedFunctor cmpG
      (HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ))) :
    G ≅ F ⋙ (ModuleCat.restrictScalars.{u} e.symm.toRingHom).mapDerivedCategory := by
  subst w
  have := ldF
  have := ldG
  let adjF := derivedExtensionScalarsAdjunction g F cmpF
  let adjG := derivedExtensionScalarsAdjunction (e.toRingHom.comp g) G cmpG
  let adjE := CategoryTheory.Adjunction.mapDerivedCategory
    (DCAG.DerivedRingIso.adjRestrictScalarsOfInv e.toRingHom e.symm.toRingHom
      e.left_inv e.right_inv)
  exact adjG.leftAdjointUniq ((adjF.comp adjE).ofNatIsoRight
    (DCAG.DerivedInverseLimit.derivedRestrictScalarsComp.{u, u}
      g e.toRingHom (e.toRingHom.comp g) rfl))

/-- Derived Hom along `e ∘ g` for `e` a ring isomorphism of the target: it is derived Hom along
`g` followed by derived restriction along `e⁻¹`.  Both are right adjoint to derived restriction
along `e ∘ g`. -/
def derivedHomRingEquivRight
    {B C C' : Type u} [CommRing B] [CommRing C] [CommRing C']
    (g : B →+* C) (e : C ≃+* C') :
    derivedHom.{u, 0} (e.toRingHom.comp g) ≅
      derivedHom.{u, 0} g ⋙
        (ModuleCat.restrictScalars.{u} e.symm.toRingHom).mapDerivedCategory := by
  let adjE := CategoryTheory.Adjunction.mapDerivedCategory
    (DCAG.DerivedRingIso.adjRestrictScalarsOfInv e.symm.toRingHom e.toRingHom
      e.right_inv e.left_inv)
  exact (derivedHomAdjunction.{u, u, 0} (e.toRingHom.comp g)).rightAdjointUniq
    ((adjE.comp (derivedHomAdjunction.{u, u, 0} g)).ofNatIsoLeft
      (DCAG.DerivedInverseLimit.derivedRestrictScalarsComp.{u, u}
        g e.toRingHom (e.toRingHom.comp g) rfl))

end Construction

end Dualizing

end
