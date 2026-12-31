/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomShift.lean,
GlobalDerivedHomShiftNaturality.lean and DerivedSheafHomContravariantCommShift.lean of the same
folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomModels
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexShift

/-!
# The derived internal Hom and the shift

Let `(C, O)` be a ringed site. This file constructs the isomorphisms

`RSheafHom(K, L[n]) ≅ RSheafHom(K, L)[n]` and `RSheafHom(K[b], L) ≅ RSheafHom(K, L)[-b]`,

natural in the objects `K` and `L` of `D(O)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomTargetShiftIso`: the first isomorphism.
* `AlgebraicGeometry.RingedSite.derivedSheafHomSourceShiftIso`: the second isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.derivedSheafHomTargetShiftIso_hom_naturality` and
  `AlgebraicGeometry.RingedSite.derivedSheafHomSourceShiftIso_hom_naturality`: they are natural.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.SheafOfModules.Tensor DerivedCategory Opposite

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

section Models

variable {A A' B B' I I' J J' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The isomorphism `RSheafHom(B, J) ≅ RSheafHom(A, I)[n]` induced by an isomorphism of complexes
`SheafHom(B, J) ≅ SheafHom(A, I)[n]`, for K-injective `I` and `J`. -/
def derivedSheafHomShiftIsoOfIso [I.IsKInjective] [J.IsKInjective] {n : ℤ}
    (e : (sheafHomComplex X B J).obj ≅ (sheafHomComplex X A I).obj⟦n⟧) :
    ((derivedSheafHomBifunctor X).obj (op (Q.obj B))).obj (Q.obj J) ≅
      (((derivedSheafHomBifunctor X).obj (op (Q.obj A))).obj (Q.obj I))⟦n⟧ :=
  derivedSheafHomComparison X B J ≪≫ Q.mapIso e ≪≫
    (Q.commShiftIso n).app (sheafHomComplex X A I).obj ≪≫
      (shiftFunctor _ n).mapIso (derivedSheafHomComparison X A I).symm

/-- `derivedSheafHomShiftIsoOfIso` as a composition. -/
theorem derivedSheafHomShiftIsoOfIso_hom [I.IsKInjective] [J.IsKInjective] {n : ℤ}
    (e : (sheafHomComplex X B J).obj ≅ (sheafHomComplex X A I).obj⟦n⟧) :
    (derivedSheafHomShiftIsoOfIso X e).hom =
      (derivedSheafHomComparison X B J).hom ≫ Q.map e.hom ≫
        (Q.commShiftIso n).hom.app (sheafHomComplex X A I).obj ≫
          (derivedSheafHomComparison X A I).inv⟦n⟧' := rfl

/-- `derivedSheafHomShiftIsoOfIso` is natural. -/
theorem derivedSheafHomShiftIsoOfIso_hom_naturality [I.IsKInjective] [J.IsKInjective]
    [I'.IsKInjective] [J'.IsKInjective] {n : ℤ}
    (e : (sheafHomComplex X B J).obj ≅ (sheafHomComplex X A I).obj⟦n⟧)
    (e' : (sheafHomComplex X B' J').obj ≅ (sheafHomComplex X A' I').obj⟦n⟧)
    (f : A' ⟶ A) (g : I ⟶ I') (h : B' ⟶ B) (k : J ⟶ J')
    (w : homMap X h k ≫ e'.hom = e.hom ≫ (homMap X f g)⟦n⟧') :
    (((derivedSheafHomBifunctor X).map (Q.map h).op).app (Q.obj J) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj B'))).map (Q.map k)) ≫
        (derivedSheafHomShiftIsoOfIso X e').hom =
      (derivedSheafHomShiftIsoOfIso X e).hom ≫
        (((derivedSheafHomBifunctor X).map (Q.map f).op).app (Q.obj I) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj A'))).map (Q.map g))⟦n⟧' := by
  have ht : Q.map (homMap X f g) ≫ (derivedSheafHomComparison X A' I').inv =
      (derivedSheafHomComparison X A I).inv ≫
        (((derivedSheafHomBifunctor X).map (Q.map f).op).app (Q.obj I) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj A'))).map (Q.map g)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← derivedSheafHomComparison_naturality X f g]
    simp
  have ht' := congrArg (shiftFunctor _ n).map ht
  rw [Functor.map_comp, Functor.map_comp] at ht'
  have hc := derivedSheafHomComparison_naturality X h k
  have hw : Q.map (homMap X h k) ≫ Q.map e'.hom = Q.map e.hom ≫ Q.map ((homMap X f g)⟦n⟧') := by
    rw [← Functor.map_comp, w, Functor.map_comp]
  rw [derivedSheafHomShiftIsoOfIso_hom, derivedSheafHomShiftIsoOfIso_hom, Category.assoc,
    reassoc_of% hc, reassoc_of% hw, Functor.commShiftIso_hom_naturality_assoc]
  exact (congrArg (_ ≫ _ ≫ _ ≫ ·) ht').trans (by simp only [Category.assoc])

/-- The isomorphism `RSheafHom(A, I[n]) ≅ RSheafHom(A, I)[n]` for K-injective `I`. -/
def derivedSheafHomTargetShiftIsoOfKInjective
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [I.IsKInjective] (n : ℤ) :
    ((derivedSheafHomBifunctor X).obj (op (Q.obj A))).obj (Q.obj (I⟦n⟧)) ≅
      (((derivedSheafHomBifunctor X).obj (op (Q.obj A))).obj (Q.obj I))⟦n⟧ :=
  derivedSheafHomShiftIsoOfIso X (sheafHomTargetShiftIso X (K := A) (M := I) n).symm

/-- `derivedSheafHomTargetShiftIsoOfKInjective` as a composition. -/
theorem derivedSheafHomTargetShiftIsoOfKInjective_hom
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [I.IsKInjective] (n : ℤ) :
    (derivedSheafHomTargetShiftIsoOfKInjective X A I n).hom =
      (derivedSheafHomComparison X A (I⟦n⟧)).hom ≫
        Q.map (sheafHomTargetShiftIso X (K := A) (M := I) n).inv ≫
          (Q.commShiftIso n).hom.app (sheafHomComplex X A I).obj ≫
            (derivedSheafHomComparison X A I).inv⟦n⟧' := rfl

/-- `derivedSheafHomTargetShiftIsoOfKInjective` is natural. -/
theorem derivedSheafHomTargetShiftIsoOfKInjective_hom_naturality [I.IsKInjective] [I'.IsKInjective]
    (f : A' ⟶ A) (g : I ⟶ I') (n : ℤ) :
    (((derivedSheafHomBifunctor X).map (Q.map f).op).app (Q.obj (I⟦n⟧)) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj A'))).map (Q.map (g⟦n⟧'))) ≫
        (derivedSheafHomTargetShiftIsoOfKInjective X A' I' n).hom =
      (derivedSheafHomTargetShiftIsoOfKInjective X A I n).hom ≫
        (((derivedSheafHomBifunctor X).map (Q.map f).op).app (Q.obj I) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj A'))).map (Q.map g))⟦n⟧' :=
  derivedSheafHomShiftIsoOfIso_hom_naturality X _ _ f g f (g⟦n⟧') <| by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
      ← sheafHomTargetShiftIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- The isomorphism `RSheafHom(A[b], I) ≅ RSheafHom(A, I)[-b]` for K-injective `I`. -/
def derivedSheafHomSourceShiftIsoOfKInjective
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [I.IsKInjective] (b : ℤ) :
    ((derivedSheafHomBifunctor X).obj (op (Q.obj (A⟦b⟧)))).obj (Q.obj I) ≅
      (((derivedSheafHomBifunctor X).obj (op (Q.obj A))).obj (Q.obj I))⟦-b⟧ :=
  derivedSheafHomShiftIsoOfIso X
    (sheafHomSourceShiftIso X (K := A) (M := I) b (-b) (by lia)).symm

/-- `derivedSheafHomSourceShiftIsoOfKInjective` is natural. -/
theorem derivedSheafHomSourceShiftIsoOfKInjective_hom_naturality [I.IsKInjective] [I'.IsKInjective]
    (f : A' ⟶ A) (g : I ⟶ I') (b : ℤ) :
    (((derivedSheafHomBifunctor X).map (Q.map (f⟦b⟧')).op).app (Q.obj I) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj (A'⟦b⟧)))).map (Q.map g)) ≫
        (derivedSheafHomSourceShiftIsoOfKInjective X A' I' b).hom =
      (derivedSheafHomSourceShiftIsoOfKInjective X A I b).hom ≫
        (((derivedSheafHomBifunctor X).map (Q.map f).op).app (Q.obj I) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj A'))).map (Q.map g))⟦-b⟧' :=
  derivedSheafHomShiftIsoOfIso_hom_naturality X _ _ f g (f⟦b⟧') g <|
    sheafHomSourceShiftIso_inv_naturality X b (-b) (by lia) f g

end Models

variable {K K' L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}

/-- If `I` represents `L`, then `I[n]` represents `L[n]`. -/
abbrev shiftModelIso {I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (e : Q.obj I ≅ L) (n : ℤ) : Q.obj (I⟦n⟧) ≅ L⟦n⟧ :=
  (Q.commShiftIso n).app I ≪≫ (shiftFunctor _ n).mapIso e

/-- If `b` represents `ψ`, then `b[n]` represents `ψ[n]`. -/
theorem Q_map_shift_eq {I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (eI : Q.obj I ≅ L) (eI' : Q.obj I' ≅ L') (ψ : L ⟶ L') (b : I ⟶ I')
    (hb : Q.map b = eI.hom ≫ ψ ≫ eI'.inv) (n : ℤ) :
    Q.map (b⟦n⟧') = (shiftModelIso X eI n).hom ≫ ψ⟦n⟧' ≫ (shiftModelIso X eI' n).inv := by
  have hb' : Q.map b ≫ eI'.hom = eI.hom ≫ ψ := by simp [hb]
  rw [← Category.assoc, Iso.eq_comp_inv]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp, ← Functor.map_comp, hb']

variable (K L) in
/-- The isomorphism `RSheafHom(K, L[n]) ≅ RSheafHom(K, L)[n]`. -/
def derivedSheafHomTargetShiftIso (n : ℤ) :
    ((derivedSheafHomBifunctor X).obj (op K)).obj (L⟦n⟧) ≅
      (((derivedSheafHomBifunctor X).obj (op K)).obj L)⟦n⟧ :=
  derivedSheafHomObjectsModelIso X (kInjectiveModelIso X K)
      (shiftModelIso X (kInjectiveModelIso X L) n) ≪≫
    derivedSheafHomTargetShiftIsoOfKInjective X (kInjectiveModel X K) (kInjectiveModel X L) n ≪≫
      (shiftFunctor _ n).mapIso
        (derivedSheafHomObjectsModelIso X (kInjectiveModelIso X K) (kInjectiveModelIso X L)).symm

/-- `derivedSheafHomTargetShiftIso` is natural. -/
theorem derivedSheafHomTargetShiftIso_hom_naturality (φ : K' ⟶ K) (ψ : L ⟶ L') (n : ℤ) :
    (((derivedSheafHomBifunctor X).map φ.op).app (L⟦n⟧) ≫
          ((derivedSheafHomBifunctor X).obj (op K')).map (ψ⟦n⟧')) ≫
        (derivedSheafHomTargetShiftIso X K' L' n).hom =
      (derivedSheafHomTargetShiftIso X K L n).hom ≫
        (((derivedSheafHomBifunctor X).map φ.op).app L ≫
          ((derivedSheafHomBifunctor X).obj (op K')).map ψ)⟦n⟧' := by
  obtain ⟨a, ha⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X K').hom ≫ φ ≫ (kInjectiveModelIso X K).inv)
  obtain ⟨b, hb⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X L).hom ≫ ψ ≫ (kInjectiveModelIso X L').inv)
  have h₁ := derivedSheafHomObjectsModelIso_hom_naturality X _ _ _ _ φ (ψ⟦n⟧') a (b⟦n⟧') ha
    (Q_map_shift_eq X _ _ ψ b hb n)
  have h₃ := derivedSheafHomObjectsModelIso_inv_naturality X _ _ _ _ φ ψ a b ha hb
  simp only [derivedSheafHomTargetShiftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% derivedSheafHomTargetShiftIsoOfKInjective_hom_naturality X a b n,
    ← Functor.map_comp, h₃, Functor.map_comp]

variable (K L) in
/-- The isomorphism `RSheafHom(K[b], L) ≅ RSheafHom(K, L)[-b]`. -/
def derivedSheafHomSourceShiftIso (b : ℤ) :
    ((derivedSheafHomBifunctor X).obj (op (K⟦b⟧))).obj L ≅
      (((derivedSheafHomBifunctor X).obj (op K)).obj L)⟦-b⟧ :=
  derivedSheafHomObjectsModelIso X (shiftModelIso X (kInjectiveModelIso X K) b)
      (kInjectiveModelIso X L) ≪≫
    derivedSheafHomSourceShiftIsoOfKInjective X (kInjectiveModel X K) (kInjectiveModel X L) b ≪≫
      (shiftFunctor _ (-b)).mapIso
        (derivedSheafHomObjectsModelIso X (kInjectiveModelIso X K) (kInjectiveModelIso X L)).symm

/-- `derivedSheafHomSourceShiftIso` is natural. -/
theorem derivedSheafHomSourceShiftIso_hom_naturality (φ : K' ⟶ K) (ψ : L ⟶ L') (b : ℤ) :
    (((derivedSheafHomBifunctor X).map (φ⟦b⟧').op).app L ≫
          ((derivedSheafHomBifunctor X).obj (op (K'⟦b⟧))).map ψ) ≫
        (derivedSheafHomSourceShiftIso X K' L' b).hom =
      (derivedSheafHomSourceShiftIso X K L b).hom ≫
        (((derivedSheafHomBifunctor X).map φ.op).app L ≫
          ((derivedSheafHomBifunctor X).obj (op K')).map ψ)⟦-b⟧' := by
  obtain ⟨a, ha⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X K').hom ≫ φ ≫ (kInjectiveModelIso X K).inv)
  obtain ⟨c, hc⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X L).hom ≫ ψ ≫ (kInjectiveModelIso X L').inv)
  have h₁ := derivedSheafHomObjectsModelIso_hom_naturality X _ _ _ _ (φ⟦b⟧') ψ (a⟦b⟧') c
    (Q_map_shift_eq X _ _ φ a ha b) hc
  have h₃ := derivedSheafHomObjectsModelIso_inv_naturality X _ _ _ _ φ ψ a c ha hc
  simp only [derivedSheafHomSourceShiftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% derivedSheafHomSourceShiftIsoOfKInjective_hom_naturality X a c b,
    ← Functor.map_comp, h₃, Functor.map_comp]

end AlgebraicGeometry.RingedSite

end
