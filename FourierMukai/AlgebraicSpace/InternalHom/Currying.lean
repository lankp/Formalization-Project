/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.TensorHomNatural

/-!
# The derived internal Hom out of a tensor product and out of a perfect internal Hom

On the derived category `D(X)` of an algebraic space, `R𝓗om(Q, R𝓗om(K, M)) ≅ R𝓗om(Q ⊗^L K, M)`,
naturally in all variables.  For `P` perfect this gives
`R𝓗om(R𝓗om(P, Q), M) ≅ R𝓗om(Q, P ⊗^L M)`, naturally in `P`, `Q` and `M`.

## Main definitions

* `FourierMukai.AlgebraicSpace.sheafHomCurryIso`: `R𝓗om(Q, R𝓗om(K, M)) ≅ R𝓗om(Q ⊗^L K, M)`.
* `FourierMukai.AlgebraicSpace.sheafHomSheafHomIso`: `R𝓗om(R𝓗om(P, Q), M) ≅ R𝓗om(Q, P ⊗^L M)` for
  `P` perfect.

## Main results

* `FourierMukai.AlgebraicSpace.sheafHomSheafHomIso_hom_naturality_right`,
  `FourierMukai.AlgebraicSpace.sheafHomSheafHomIso_hom_naturality_left`: naturality in `Q` and in
  `P`.

## References

* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- `R𝓗om(Q, R𝓗om(K, M)) ≅ R𝓗om(Q ⊗^L K, M)`, naturally in `M` ([Stacks, Tag 08J9]): both sides
are right adjoint to `A ↦ (A ⊗^L Q) ⊗^L K`, by the adjunction of the derived tensor product with
`R𝓗om` and its associativity, which are AxiomMath's.  AxiomMath has the isomorphism for a ringed
site (`AlgebraicGeometry.RingedSite.derivedCurryNatIso`); it is a statement on another model of the
derived category and another internal Hom, and is not used here. -/
def sheafHomCurryIso (Q K : D B S hS X) :
    (sheafHom X).obj (op K) ⋙ (sheafHom X).obj (op Q) ≅ (sheafHom X).obj (op (tensorObj Q K)) :=
  conjugateIsoEquiv ((tensorSheafHomAdj Q).comp (tensorSheafHomAdj K))
    (tensorSheafHomAdj (tensorObj Q K)) (tensorAssoc Q K).symm

/-- `sheafHomCurryIso` is natural in the first variable. -/
theorem sheafHomCurryIso_hom_naturality_left {Q' Q : D B S hS X} (q : Q' ⟶ Q) (K : D B S hS X) :
    Functor.whiskerLeft ((sheafHom X).obj (op K)) ((sheafHom X).map q.op) ≫
        (sheafHomCurryIso Q' K).hom =
      (sheafHomCurryIso Q K).hom ≫ (sheafHom X).map (((tensor X).map q).app K).op := by
  simp only [sheafHomCurryIso, conjugateIsoEquiv_apply_hom]
  rw [← conjugateEquiv_tensorSheafHomAdj q, ← conjugateEquiv_whiskerRight, conjugateEquiv_comp,
    ← conjugateEquiv_tensorSheafHomAdj, conjugateEquiv_comp]
  refine congrArg (conjugateEquiv _ _) ?_
  ext A
  exact (tensorAssoc_inv_naturality_middle q K A).symm

/-- `sheafHomCurryIso` is natural in the second variable. -/
theorem sheafHomCurryIso_hom_naturality_right (Q : D B S hS X) {K' K : D B S hS X} (k : K' ⟶ K) :
    Functor.whiskerRight ((sheafHom X).map k.op) ((sheafHom X).obj (op Q)) ≫
        (sheafHomCurryIso Q K').hom =
      (sheafHomCurryIso Q K).hom ≫ (sheafHom X).map (((tensor X).obj Q).map k).op := by
  simp only [sheafHomCurryIso, conjugateIsoEquiv_apply_hom]
  rw [← conjugateEquiv_tensorSheafHomAdj k, ← conjugateEquiv_whiskerLeft, conjugateEquiv_comp,
    ← conjugateEquiv_tensorSheafHomAdj, conjugateEquiv_comp]
  refine congrArg (conjugateEquiv _ _) ?_
  ext A
  exact (tensorAssoc_inv_naturality_right Q k A).symm

/-- `R𝓗om(P^∨, -) ≅ P ⊗^L -` for `P` perfect ([Stacks, Tag 08JJ]). -/
def sheafHomDualIsoTensorLeft (P : D B S hS X) (hP : Perf X P) :
    (sheafHom X).obj (op (dual P)) ≅ (tensor X).obj P :=
  sheafHomDualIsoTensorRight P hP ≪≫ ((tensorBraiding X).app P).symm

/-- `sheafHomDualIsoTensorLeft` is natural in the perfect object `P`. -/
theorem sheafHomDualIsoTensorLeft_naturality {P P' : D B S hS X} (hP : Perf X P)
    (hP' : Perf X P') (p : P ⟶ P') :
    (sheafHom X).map (dualMap p).op ≫ (sheafHomDualIsoTensorLeft P' hP').hom =
      (sheafHomDualIsoTensorLeft P hP).hom ≫ (tensor X).map p := by
  simp only [sheafHomDualIsoTensorLeft, Iso.trans_hom, Iso.symm_hom, Iso.app_inv]
  rw [reassoc_of% (sheafHomDualIsoTensorRight_naturality hP hP' p), Category.assoc,
    (tensorBraiding X).inv.naturality p]

/-- **`R𝓗om(R𝓗om(P, Q), M) ≅ R𝓗om(Q, P ⊗^L M)`** for `P` perfect, naturally in `M`: the composite
of `R𝓗om(P, Q) ≅ Q ⊗^L P^∨` ([Stacks, Tag 08JJ]), of
`R𝓗om(Q ⊗^L P^∨, M) ≅ R𝓗om(Q, R𝓗om(P^∨, M))` ([Stacks, Tag 08J9]) and of `R𝓗om(P^∨, M) ≅ P ⊗^L M`
([Stacks, Tag 08JJ]). -/
def sheafHomSheafHomIso (P Q : D B S hS X) (hP : Perf X P) :
    (sheafHom X).obj (op (sheafHomObj P Q)) ≅ (tensor X).obj P ⋙ (sheafHom X).obj (op Q) :=
  (sheafHom X).mapIso ((sheafHomIsoTensorDualRight P hP).app Q).symm.op ≪≫
    (sheafHomCurryIso Q (dual P)).symm ≪≫
      Functor.isoWhiskerRight (sheafHomDualIsoTensorLeft P hP) ((sheafHom X).obj (op Q))

/-- `sheafHomSheafHomIso` is natural in `Q`. -/
theorem sheafHomSheafHomIso_hom_naturality_right (P : D B S hS X) (hP : Perf X P)
    {Q' Q : D B S hS X} (q : Q' ⟶ Q) :
    (sheafHom X).map (((sheafHom X).obj (op P)).map q).op ≫ (sheafHomSheafHomIso P Q' hP).hom =
      (sheafHomSheafHomIso P Q hP).hom ≫
        Functor.whiskerLeft ((tensor X).obj P) ((sheafHom X).map q.op) := by
  have h₁ : (((sheafHom X).obj (op P)).map q).op ≫
        ((sheafHomIsoTensorDualRight P hP).app Q').symm.op.hom =
      ((sheafHomIsoTensorDualRight P hP).app Q).symm.op.hom ≫
        (((tensor X).map q).app (dual P)).op :=
    congrArg Quiver.Hom.op ((sheafHomIsoTensorDualRight P hP).inv.naturality q).symm
  have h₂ := (CommSq.mk (sheafHomCurryIso_hom_naturality_left q (dual P))).vert_inv.w
  simp only [sheafHomSheafHomIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, reassoc_of% h₂,
    ← Functor.whiskerLeft_comp_whiskerRight]

/-- `sheafHomSheafHomIso` is natural in the perfect object `P`. -/
theorem sheafHomSheafHomIso_hom_naturality_left {P P' : D B S hS X} (hP : Perf X P)
    (hP' : Perf X P') (p : P ⟶ P') (Q : D B S hS X) :
    (sheafHom X).map (((sheafHom X).map p.op).app Q).op ≫ (sheafHomSheafHomIso P' Q hP').hom =
      (sheafHomSheafHomIso P Q hP).hom ≫
        Functor.whiskerRight ((tensor X).map p) ((sheafHom X).obj (op Q)) := by
  have h₀ := NatTrans.congr_app (sheafHomIsoTensorDualRight_naturality hP hP' p) Q
  have h₁ : (((sheafHom X).map p.op).app Q).op ≫
        ((sheafHomIsoTensorDualRight P' hP').app Q).symm.op.hom =
      ((sheafHomIsoTensorDualRight P hP).app Q).symm.op.hom ≫
        (((tensor X).obj Q).map (dualMap p)).op :=
    congrArg Quiver.Hom.op (CommSq.vert_inv (g := (sheafHomIsoTensorDualRight P' hP').app Q)
      (h := (sheafHomIsoTensorDualRight P hP).app Q) ⟨h₀⟩).w.symm
  have h₂ := (CommSq.mk (sheafHomCurryIso_hom_naturality_right Q (dualMap p))).vert_inv.w
  simp only [sheafHomSheafHomIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, reassoc_of% h₂,
    ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp,
    sheafHomDualIsoTensorLeft_naturality hP hP' p]

/-- `R𝓗om(R𝓗om(P, Q), M) ≅ R𝓗om(Q, P ⊗^L M)` for `P` perfect, at one object `M`. -/
def sheafHomSheafHomIsoApp (P Q M : D B S hS X) (hP : Perf X P) :
    sheafHomObj (sheafHomObj P Q) M ≅ sheafHomObj Q (tensorObj P M) :=
  (sheafHomSheafHomIso P Q hP).app M

/-- `sheafHomSheafHomIsoApp` is natural in `Q`. -/
theorem sheafHomSheafHomIsoApp_hom_naturality_right (P : D B S hS X) (hP : Perf X P)
    {Q' Q : D B S hS X} (q : Q' ⟶ Q) (M : D B S hS X) :
    ((sheafHom X).map (((sheafHom X).obj (op P)).map q).op).app M ≫
        (sheafHomSheafHomIsoApp P Q' M hP).hom =
      (sheafHomSheafHomIsoApp P Q M hP).hom ≫ ((sheafHom X).map q.op).app (tensorObj P M) :=
  NatTrans.congr_app (sheafHomSheafHomIso_hom_naturality_right P hP q) M

/-- `sheafHomSheafHomIsoApp` is natural in the perfect object `P`. -/
theorem sheafHomSheafHomIsoApp_hom_naturality_left {P P' : D B S hS X} (hP : Perf X P)
    (hP' : Perf X P') (p : P ⟶ P') (Q M : D B S hS X) :
    ((sheafHom X).map (((sheafHom X).map p.op).app Q).op).app M ≫
        (sheafHomSheafHomIsoApp P' Q M hP').hom =
      (sheafHomSheafHomIsoApp P Q M hP).hom ≫
        ((sheafHom X).obj (op Q)).map (((tensor X).map p).app M) :=
  NatTrans.congr_app (sheafHomSheafHomIso_hom_naturality_left hP hP' p Q) M

end FourierMukai.AlgebraicSpace
