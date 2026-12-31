/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/TorIndependentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatBaseChange
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction

/-!
# Tor independence over a polynomial algebra, and transport along an isomorphism of rings

Let `A` and `S` be Tor independent `R`-algebras and `P = R[x_1, …, x_n] → A` a homomorphism of
`R`-algebras.  Then `A` and `S[x_1, …, x_n]` are Tor independent over `P`.  For a ring homomorphism
`g : B → C` and an isomorphism `e : C ≃ C'`, the derived extension of scalars and the derived Hom
along `e ∘ g` are those along `g`, followed by restriction along `e⁻¹`.  These are the steps in the
base change of the upper shriek for Tor independent algebras ([Stacks, Tag 0BZR]).

## Main definitions

* `Dualizing.extendScalarsObjIso`: extension of scalars along `R → P` is `P ⊗_R M`.
* `Dualizing.derivedExtensionRingEquivRight`: the derived extension of scalars along `e ∘ g`.
* `Dualizing.derivedHomRingEquivRight`: the derived Hom along `e ∘ g`.

## Main results

* `Dualizing.torIndependent_mvPolynomialBaseChange`: Tor independence over `P`.

## References

* [Stacks Project, Tag 0BZR](https://stacks.math.columbia.edu/tag/0BZR)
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

/-- Extension of scalars along `R → P` of an `R`-module `M` is `P ⊗_R M`. -/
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

/-- `R[x_1, …, x_n] ⊗_R S = S[x_1, …, x_n]` for an `R`-algebra `S`. -/
private def polynomialBaseChangeModuleIso
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    letI := (MvPolynomial.map (σ := Fin n) (algebraMap R S)).toAlgebra
    (ModuleCat.extendScalars (algebraMap R (MvPolynomial (Fin n) R))).obj (ModuleCat.of R S) ≅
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

/-- The `P`-module `A`, restricted to `R`, is the `R`-module `A`. -/
private def restrictScalarsLinearEquiv (R P A : Type u) [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A] :
    (ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A) ≃ₗ[R] A :=
  { toFun := fun a ↦ (a : A)
    invFun := fun a ↦ (a : (ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A))
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun r a ↦ IsScalarTower.algebraMap_smul P r (show A from a) }

/-- The `P`-module `A ⊗_R M`, restricted to `R`, is the tensor product of the restriction of `A`
with `M`. -/
private def restrictTensorObjIso
    {R P A : Type u} [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
    (M : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P (A ⊗[R] M)) ≅
      (tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
        (ModuleCat.of P A))).obj M := by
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
            exact congrArg₂ (fun x y ↦ x + y) hx hy }
  let e₁ : ModuleCat.of R (A ⊗[R] M) ≃ₗ[R]
      (tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
        (ModuleCat.of P A))).obj M :=
    TensorProduct.congr (restrictScalarsLinearEquiv R P A).symm (LinearEquiv.refl R M)
  exact (e₀.trans e₁).toModuleIso

/-- `A ⊗_P (P ⊗_R M) = A ⊗_R M` as `R`-modules, naturally in the `R`-module `M`. -/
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

/-- The homology of `A ⊗_P (P ⊗_R K)`, restricted to `R`, is the homology of `A ⊗_R K`, if `P` is a
flat `R`-algebra. -/
private def restrictHomologyIso
    (R P A : Type u) [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ) :
    (ModuleCat.restrictScalars (algebraMap R P)).obj
        ((((tensorLeft (ModuleCat.of P A)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (((ModuleCat.extendScalars (algebraMap R P)).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj K)).homology i) ≅
      (((tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
        (ModuleCat.of P A))).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology i := by
  let G := ModuleCat.restrictScalars (algebraMap R P)
  let C := ((tensorLeft (ModuleCat.of P A)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (((ModuleCat.extendScalars (algebraMap R P)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
  let e₀ : G.obj (C.homology i) ≅
      (((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj C).homology i) :=
    (ShortComplex.mapHomologyIso (C.sc i) G).symm ≪≫
      HomologicalComplex.homologyMapIso
        (Iso.refl ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj C)) i
  let e₁ := HomologicalComplex.homologyMapIso
    ((NatIso.mapHomologicalComplex
      (cancelPolynomialBaseChangeNatIso (R := R) (P := P) (A := A))
      (ComplexShape.down ℕ)).app K) i
  exact e₀ ≪≫ e₁

/-- If `A` and `S` are Tor independent over `R`, then `A ⊗_R Q` has no homology in positive degrees
for the projective resolution `Q` of `S`, with `A` the restriction of a `P`-module. -/
private lemma isZero_homology_tensorLeft_projectiveResolution
    (R P A S : Type u) [CommRing R] [CommRing P] [CommRing A] [CommRing S]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A] [Algebra R S]
    (h : TorIndependent R A S) (i : ℕ) (hi : 0 < i) :
    IsZero ((((tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
      (ModuleCat.of P A))).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (projectiveResolution (ModuleCat.of R S)).complex).homology i) := by
  rw [torIndependent_iff_isZero_tor] at h
  have hz : IsZero (((tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
      (ModuleCat.of P A))).leftDerived i).obj (ModuleCat.of R S)) :=
    IsZero.of_iso (h i hi) (((Tor (ModuleCat R) i).mapIso
      (restrictScalarsLinearEquiv R P A).toModuleIso).app (ModuleCat.of R S))
  exact hz.of_iso ((projectiveResolution (ModuleCat.of R S)).isoLeftDerivedObj
    (tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A))) i).symm

/-- **Tor independence over a polynomial algebra**: if `A` and `S` are Tor independent over `R` and
`A` is an algebra over `P = R[x_1, …, x_n]` by a homomorphism of `R`-algebras, then `A` and
`S[x_1, …, x_n]` are Tor independent over `P`. -/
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
  rw [torIndependent_iff_isZero_tor]
  intro i hi
  let P := MvPolynomial (Fin n) R
  let P' := MvPolynomial (Fin n) S
  let F := ModuleCat.extendScalars (algebraMap R P)
  let : PreservesFiniteLimits F :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u}
      (algebraMap R P) (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R P))
  let Q₀ := projectiveResolution (ModuleCat.of R S)
  let Q := F.mapProjectiveResolution Q₀
  let eS : F.obj (ModuleCat.of R S) ≅ ModuleCat.of P P' := polynomialBaseChangeModuleIso n
  let eTor := ((Tor (ModuleCat P) i).obj (ModuleCat.of P A)).mapIso eS
  refine IsZero.of_iso ?_ eTor.symm
  let eQ := Q.isoLeftDerivedObj (tensorLeft (ModuleCat.of P A)) i
  refine IsZero.of_iso ?_ eQ
  rw [ModuleCat.isZero_iff_subsingleton]
  change Subsingleton ((ModuleCat.restrictScalars (algebraMap R P)).obj
    ((((tensorLeft (ModuleCat.of P A)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      Q.complex).homology i))
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((isZero_homology_tensorLeft_projectiveResolution R P A S h i hi).of_iso
      (restrictHomologyIso R P A Q₀.complex i))

end TorIndependence

section Construction

attribute [local implicit_reducible] extensionOfScalarsComplexGeneral
  extensionOfScalarsComplex

/-- **The derived extension of scalars along `e ∘ g`, for an isomorphism of rings `e`**, is the
derived extension of scalars along `g`, followed by restriction along `e⁻¹`. -/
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

/-- **The derived Hom along `e ∘ g`, for an isomorphism of rings `e`**, is the derived Hom along
`g`, followed by restriction along `e⁻¹`. -/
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
