/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import FourierMukai.Tags.Attribute

/-!
# Lemma 3.1(1): `⟨H⟩^[a,b]` and its closure properties

Lemma 3.1(1) of

  P. Lank, B. Pauwels, *Gluing weak approximability along recollements*:
`⟨H⟩^[a,b] = smd(Coprod(H[a,b]))` is the smallest strictly full subcategory of `T`
containing `H[a,b]` and closed under small coproducts, extensions and direct
summands.

Two pieces of Mathlib infrastructure are proved here on the way, and are reusable independently of
[LP26]:

* the retract closure of a class closed under `Discrete J`-colimits is closed under
  them (an instance);
* the retract closure of a class closed under extensions is closed under
  extensions (`FourierMukai.WeakApproximability.retractClosure_isTriangulatedClosed₂`).

The six items of the lemma are stated for the `envelope` of
`FourierMukai/WeakApproximability/Defs.lean`.

## Main results

* `FourierMukai.WeakApproximability.envelope_isClosedUnderColimitsOfShape_discrete`: Lemma 3.1(1) ,
  coproduct part.
* `FourierMukai.WeakApproximability.envelope_isTriangulatedClosed₂`: Lemma 3.1(1) , extension part.
* `FourierMukai.WeakApproximability.envelope_isStableUnderRetracts`: Lemma 3.1(1) , direct-summand
  part.
* `FourierMukai.WeakApproximability.envelope_isClosedUnderIsomorphisms`: Lemma 3.1(1): the envelope
  is strictly full.
* `FourierMukai.WeakApproximability.shiftInterval_le_envelope`: Lemma 3.1(1): the envelope contains
  `H[a,b]`.
* `FourierMukai.WeakApproximability.envelope_le_of_shiftInterval_le`: Lemma 3.1(1) , minimality.

## References

* [LP26, Lemma 3.1 (1)]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

section

universe u v w

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C]

/-- The coproduct of a family of retracts of objects satisfying `P` is a
retract of the coproduct of those objects. -/
private lemma prop_coproduct_retractClosure (P : ObjectProperty C) {J : Type w}
    (F : J → C) [HasCoproducts.{w} C]
    [P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hF : ∀ j, P.retractClosure (F j)) : P.retractClosure (∐ F) := by
  choose G hG hr using hF
  let r (j : J) : Retract (F j) (G j) := (hr j).some
  let i : (∐ F) ⟶ (∐ G) := Sigma.desc fun j ↦ (r j).i ≫ Sigma.ι G j
  let s : (∐ G) ⟶ (∐ F) := Sigma.desc fun j ↦ (r j).r ≫ Sigma.ι F j
  refine ⟨∐ G, P.prop_colimit (Discrete.functor G) (fun j ↦ hG j.as), ⟨i, s, ?_⟩⟩
  apply Sigma.hom_ext
  intro j
  simp [i, s, Category.assoc]

/-- Retract closure preserves closure under coproducts indexed by `Discrete J`. -/
private lemma prop_colimit_retractClosure (P : ObjectProperty C) {J : Type w}
    [HasCoproducts.{w} C] (F : Discrete J ⥤ C)
    [P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hF : ∀ j, P.retractClosure (F.obj j)) : P.retractClosure (colimit F) := by
  let f : J → C := fun j ↦ F.obj ⟨j⟩
  have hf : ∀ j, P.retractClosure (f j) := fun j ↦ hF ⟨j⟩
  exact P.retractClosure.prop_of_iso (HasColimit.isoOfNatIso Discrete.natIsoFunctor).symm
    (prop_coproduct_retractClosure P f hf)

instance (P : ObjectProperty C) (J : Type w) [HasCoproducts.{w} C]
    [P.IsClosedUnderColimitsOfShape (Discrete J)] :
    P.retractClosure.IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨hX⟩
    exact P.retractClosure.prop_of_iso
      ((colimit.isColimit hX.diag).coconePointUniqueUpToIso hX.isColimit)
      (prop_colimit_retractClosure P hX.diag hX.prop_diag_obj)

/-- The preimage of a property closed under extensions by a triangulated functor is closed under
extensions. -/
instance {D : Type*} [Category* D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [Preadditive C] [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] : (P.inverseImage F).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ P.ext_of_isTriangulatedClosed₂ _ (F.map_distinguished T hT) h₁ h₃

end CategoryTheory.ObjectProperty

end

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

variable {C : Type u} [Category.{v} C]

section RetractClosure

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Retract closure preserves closure under extensions in a pretriangulated category. -/
instance retractClosure_isTriangulatedClosed₂ (P : ObjectProperty C)
    [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms] :
    P.retractClosure.IsTriangulatedClosed₂ := by
  apply ObjectProperty.IsTriangulatedClosed₂.mk'
  intro T hT h₁ h₃
  have hE : ObjectProperty.extensionProduct P.retractClosure P.retractClosure T.obj₂ :=
    ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, h₁, h₃⟩
  have hR : (ObjectProperty.extensionProduct P P).retractClosure T.obj₂ :=
    ObjectProperty.extensionProduct_retractClosure_retractClosure_le P P T.obj₂ hE
  have hPP : ObjectProperty.extensionProduct P P ≤ P :=
    ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ (le_refl P) (le_refl P)
  exact ObjectProperty.monotone_retractClosure hPP T.obj₂ hR

end RetractClosure

section Envelope

variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

variable (H : C) (a b : ℤ)

/-- `⟨H⟩^[a,b]` is the closure of `Coprod (H[a,b])` under direct summands. -/
lemma envelope_eq_retractClosure :
    envelope.{w} H a b = (Coprod.{w} (shiftInterval H a b)).retractClosure := rfl

/-- **Lemma 3.1(1)** (`lem:closures1`), coproduct part.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] $\overline{\langle
H\rangle}^{[a,b]}$ is closed under small coproducts, extensions, and direct summands; in fact, it is
the smallest strictly full subcategory of $\mathcal{T}$ closed under these operations that contains
$H[a,b]$. -/
@[paper LP26 "lem:closures1" "(coproducts)"]
theorem envelope_isClosedUnderColimitsOfShape_discrete [HasCoproducts.{v} C] (J : Type v) :
    (envelope.{v} H a b).IsClosedUnderColimitsOfShape (Discrete J) := by
  rw [envelope_eq_retractClosure]
  infer_instance

/-- **Lemma 3.1(1)** (`lem:closures1`), extension part.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] $\overline{\langle
H\rangle}^{[a,b]}$ is closed under small coproducts, extensions, and direct summands; in fact, it is
the smallest strictly full subcategory of $\mathcal{T}$ closed under these operations that contains
$H[a,b]$. -/
@[paper LP26 "lem:closures1" "(extensions)"]
theorem envelope_isTriangulatedClosed₂ : (envelope.{v} H a b).IsTriangulatedClosed₂ := by
  rw [envelope_eq_retractClosure]
  infer_instance

/-- **Lemma 3.1(1)** (`lem:closures1`), direct-summand part.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] $\overline{\langle
H\rangle}^{[a,b]}$ is closed under small coproducts, extensions, and direct summands; in fact, it is
the smallest strictly full subcategory of $\mathcal{T}$ closed under these operations that contains
$H[a,b]$. -/
@[paper LP26 "lem:closures1" "(direct summands)"]
theorem envelope_isStableUnderRetracts : (envelope.{v} H a b).IsStableUnderRetracts := by
  rw [envelope_eq_retractClosure]
  infer_instance

/-- **Lemma 3.1(1)** (`lem:closures1`): the envelope is strictly full.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] $\overline{\langle
H\rangle}^{[a,b]}$ is closed under small coproducts, extensions, and direct summands; in fact, it is
the smallest strictly full subcategory of $\mathcal{T}$ closed under these operations that contains
$H[a,b]$. -/
@[paper LP26 "lem:closures1" "(strictly full)"]
theorem envelope_isClosedUnderIsomorphisms : (envelope.{v} H a b).IsClosedUnderIsomorphisms := by
  rw [envelope_eq_retractClosure]
  infer_instance

/-- **Lemma 3.1(1)** (`lem:closures1`): the envelope contains `H[a,b]`.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] $\overline{\langle
H\rangle}^{[a,b]}$ is closed under small coproducts, extensions, and direct summands; in fact, it is
the smallest strictly full subcategory of $\mathcal{T}$ closed under these operations that contains
$H[a,b]$. -/
@[paper LP26 "lem:closures1" "(contains H[a,b])"]
theorem shiftInterval_le_envelope : shiftInterval H a b ≤ envelope.{v} H a b := fun X hX ↦
  ObjectProperty.le_retractClosure _ X (Coprod.of_mem X hX)

/-- The object `H` lies in `⟨H⟩^[0,0]`. -/
lemma self_mem_envelope_zero : envelope.{v} H 0 0 H :=
  shiftInterval_le_envelope H 0 0 H (shiftInterval_self H le_rfl le_rfl)

/-- **Lemma 3.1(1)** (`lem:closures1`), minimality.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] $\overline{\langle
H\rangle}^{[a,b]}$ is closed under small coproducts, extensions, and direct summands; in fact, it is
the smallest strictly full subcategory of $\mathcal{T}$ closed under these operations that contains
$H[a,b]$. -/
@[paper LP26 "lem:closures1" "(smallest)"]
theorem envelope_le_of_shiftInterval_le {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [∀ (J : Type v), Q.IsClosedUnderColimitsOfShape (Discrete J)]
    [Q.IsTriangulatedClosed₂] [Q.IsStableUnderRetracts]
    (hQ : shiftInterval H a b ≤ Q) : envelope.{v} H a b ≤ Q := by
  rw [envelope, ObjectProperty.retractClosure_le_iff]
  exact Coprod.le hQ

end Envelope

end FourierMukai.WeakApproximability
