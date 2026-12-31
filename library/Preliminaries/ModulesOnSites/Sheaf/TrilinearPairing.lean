/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TrilinearPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorBilinear
public import Preliminaries.Tags.StacksAttribute

/-!
# Trilinear pairings of sheaves of modules
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules

universe w v u

namespace DCAG.SheafOfModules

section Ext

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Two morphisms from `((X × Y) × Z) × T` agree if they agree on sections. -/
lemma hom_ext_prodProd_left {X Y Z T E : Sheaf J (Type w)} {m m' : ((X ⨯ Y) ⨯ Z) ⨯ T ⟶ E}
    (h : ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z) (t : (sectionsFunctor J U).obj T),
      (sectionsFunctor J U).map m
          (Functor.prodObjMk (Functor.prodObjMk (Functor.prodObjMk x y) z) t) =
        (sectionsFunctor J U).map m'
          (Functor.prodObjMk (Functor.prodObjMk (Functor.prodObjMk x y) z) t)) :
    m = m' := by
  refine hom_ext_prodProd fun U p z t ↦ ?_
  have key := h U ((sectionsFunctor J U).map prod.fst p)
    ((sectionsFunctor J U).map prod.snd p) z t
  rwa [Functor.prodObjMk_map_fst_map_snd] at key

/-- Two morphisms from `(X × (Y × Z)) × T` agree if they agree on sections. -/
lemma hom_ext_prodProd_mid {X Y Z T E : Sheaf J (Type w)} {m m' : (X ⨯ (Y ⨯ Z)) ⨯ T ⟶ E}
    (h : ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z) (t : (sectionsFunctor J U).obj T),
      (sectionsFunctor J U).map m
          (Functor.prodObjMk (Functor.prodObjMk x (Functor.prodObjMk y z)) t) =
        (sectionsFunctor J U).map m'
          (Functor.prodObjMk (Functor.prodObjMk x (Functor.prodObjMk y z)) t)) :
    m = m' := by
  refine hom_ext_prodProd fun U x p t ↦ ?_
  have key := h U x ((sectionsFunctor J U).map prod.fst p)
    ((sectionsFunctor J U).map prod.snd p) t
  rwa [Functor.prodObjMk_map_fst_map_snd] at key

/-- Two morphisms from `(X × Y) × (Z × T)` agree if they agree on sections. -/
lemma hom_ext_prodProd_right {X Y Z T E : Sheaf J (Type w)} {m m' : (X ⨯ Y) ⨯ (Z ⨯ T) ⟶ E}
    (h : ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z) (t : (sectionsFunctor J U).obj T),
      (sectionsFunctor J U).map m
          (Functor.prodObjMk (Functor.prodObjMk x y) (Functor.prodObjMk z t)) =
        (sectionsFunctor J U).map m'
          (Functor.prodObjMk (Functor.prodObjMk x y) (Functor.prodObjMk z t))) :
    m = m' := by
  refine hom_ext_prodProd fun U x y p ↦ ?_
  have key := h U x y ((sectionsFunctor J U).map prod.fst p)
    ((sectionsFunctor J U).map prod.snd p)
  rwa [Functor.prodObjMk_map_fst_map_snd] at key

/-- Two morphisms from `((X × Y) × Z) × T` are equal if and only if they agree on sections. -/
private lemma eq_iff_forall_prodProd_left {X Y Z T E : Sheaf J (Type w)}
    {m m' : ((X ⨯ Y) ⨯ Z) ⨯ T ⟶ E} :
    m = m' ↔ ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z) (t : (sectionsFunctor J U).obj T),
      (sectionsFunctor J U).map m
          (Functor.prodObjMk (Functor.prodObjMk (Functor.prodObjMk x y) z) t) =
        (sectionsFunctor J U).map m'
          (Functor.prodObjMk (Functor.prodObjMk (Functor.prodObjMk x y) z) t) :=
  ⟨fun h U x y z t ↦ by rw [h], hom_ext_prodProd_left⟩

/-- Two morphisms from `(X × (Y × Z)) × T` are equal if and only if they agree on sections. -/
private lemma eq_iff_forall_prodProd_mid {X Y Z T E : Sheaf J (Type w)}
    {m m' : (X ⨯ (Y ⨯ Z)) ⨯ T ⟶ E} :
    m = m' ↔ ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z) (t : (sectionsFunctor J U).obj T),
      (sectionsFunctor J U).map m
          (Functor.prodObjMk (Functor.prodObjMk x (Functor.prodObjMk y z)) t) =
        (sectionsFunctor J U).map m'
          (Functor.prodObjMk (Functor.prodObjMk x (Functor.prodObjMk y z)) t) :=
  ⟨fun h U x y z t ↦ by rw [h], hom_ext_prodProd_mid⟩

/-- Two morphisms from `(X × Y) × (Z × T)` are equal if and only if they agree on sections. -/
private lemma eq_iff_forall_prodProd_right {X Y Z T E : Sheaf J (Type w)}
    {m m' : (X ⨯ Y) ⨯ (Z ⨯ T) ⟶ E} :
    m = m' ↔ ∀ (U : Cᵒᵖ) (x : (sectionsFunctor J U).obj X) (y : (sectionsFunctor J U).obj Y)
      (z : (sectionsFunctor J U).obj Z) (t : (sectionsFunctor J U).obj T),
      (sectionsFunctor J U).map m
          (Functor.prodObjMk (Functor.prodObjMk x y) (Functor.prodObjMk z t)) =
        (sectionsFunctor J U).map m'
          (Functor.prodObjMk (Functor.prodObjMk x y) (Functor.prodObjMk z t)) :=
  ⟨fun h U x y z t ↦ by rw [h], hom_ext_prodProd_right⟩

end Ext

/-! ### Trilinear pairings of the underlying sheaves of sets -/

section Pairing

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w})

variable {A B D N : SheafOfModules.{w} R}

/-- The value of a morphism `(A × B) × D ⟶ N` on sections. -/
def pairingApp₃
    (p : (moduleSheaf R A ⨯ moduleSheaf R B) ⨯ moduleSheaf R D ⟶ moduleSheaf R N) (U : Cᵒᵖ)
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B))
    (c : (sectionsFunctor J U).obj (moduleSheaf R D)) :
    (sectionsFunctor J U).obj (moduleSheaf R N) :=
  (sectionsFunctor J U).map p (Functor.prodObjMk (Functor.prodObjMk a b) c)

variable (p : (moduleSheaf R A ⨯ moduleSheaf R B) ⨯ moduleSheaf R D ⟶ moduleSheaf R N)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The values of a pairing commute with restriction. -/
lemma pairingApp₃_naturality {U V : Cᵒᵖ} (g : U ⟶ V)
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B))
    (c : (sectionsFunctor J U).obj (moduleSheaf R D)) :
    N.val.map g (pairingApp₃ R p U a b c) =
      pairingApp₃ R p V (A.val.map g a) (B.val.map g b) (D.val.map g c) := by
  let θ : sectionsFunctor.{w} J U ⟶ sectionsFunctor.{w} J V := sectionsRestrict (J := J) g
  have h₁ := Functor.natTrans_app_map_apply θ p
    (Functor.prodObjMk (P := sectionsFunctor J U)
      (A := moduleSheaf R A ⨯ moduleSheaf R B) (B := moduleSheaf R D)
      (Functor.prodObjMk (P := sectionsFunctor J U)
        (A := moduleSheaf R A) (B := moduleSheaf R B) a b) c)
  have h₂ := Functor.prodObjMk_naturality (Q := sectionsFunctor J V) θ
    (A := moduleSheaf R A ⨯ moduleSheaf R B) (B := moduleSheaf R D)
    (Functor.prodObjMk (P := sectionsFunctor J U)
      (A := moduleSheaf R A) (B := moduleSheaf R B) a b) c
  have h₃ := Functor.prodObjMk_naturality (Q := sectionsFunctor J V) θ
    (A := moduleSheaf R A) (B := moduleSheaf R B) a b
  rw [h₃] at h₂
  rwa [h₂] at h₁

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- Two pairings with the same values are equal. -/
lemma pairing₃_ext
    {p p' : (moduleSheaf R A ⨯ moduleSheaf R B) ⨯ moduleSheaf R D ⟶ moduleSheaf R N}
    (h : ∀ (U : Cᵒᵖ) (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B))
      (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
      pairingApp₃ R p U a b c = pairingApp₃ R p' U a b c) : p = p' :=
  hom_ext_prodProd fun U a b c ↦ h U a b c

/-- The pairing `p : (A × B) × D ⟶ N` is linear in each variable. -/
structure IsTrilinearPairing
    (p : (moduleSheaf R A ⨯ moduleSheaf R B) ⨯ moduleSheaf R D ⟶ moduleSheaf R N) : Prop where
  /-- The pairing is additive in its first argument. -/
  add_left : ∀ (U : Cᵒᵖ) (a a' : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B))
    (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
    pairingApp₃ R p U (a + a') b c = pairingApp₃ R p U a b c + pairingApp₃ R p U a' b c
  /-- The pairing is additive in its second argument. -/
  add_mid : ∀ (U : Cᵒᵖ) (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b b' : (sectionsFunctor J U).obj (moduleSheaf R B))
    (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
    pairingApp₃ R p U a (b + b') c = pairingApp₃ R p U a b c + pairingApp₃ R p U a b' c
  /-- The pairing is additive in its third argument. -/
  add_right : ∀ (U : Cᵒᵖ) (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B))
    (c c' : (sectionsFunctor J U).obj (moduleSheaf R D)),
    pairingApp₃ R p U a b (c + c') = pairingApp₃ R p U a b c + pairingApp₃ R p U a b c'
  /-- Scalars come out of the first argument of the pairing. -/
  smul_left : ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B))
    (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
    pairingApp₃ R p U (r • a) b c = r • pairingApp₃ R p U a b c
  /-- Scalars come out of the second argument of the pairing. -/
  smul_mid : ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B))
    (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
    pairingApp₃ R p U a (r • b) c = r • pairingApp₃ R p U a b c
  /-- Scalars come out of the third argument of the pairing. -/
  smul_right : ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B))
    (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
    pairingApp₃ R p U a b (r • c) = r • pairingApp₃ R p U a b c

end Pairing

/-! ### Trilinearity as six commuting squares -/

section Squares

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w}) {A B D N : SheafOfModules.{w} R}
  (p : (moduleSheaf R A ⨯ moduleSheaf R B) ⨯ moduleSheaf R D ⟶ moduleSheaf R N)

/-- The square of additivity in the first variable. -/
def addLeftSquare₃ : Prop :=
  prod.map (prod.map (moduleAddHom R A) (𝟙 (moduleSheaf R B))) (𝟙 (moduleSheaf R D)) ≫ p =
    prod.lift
        (prod.lift (prod.lift (prod.fst ≫ prod.fst ≫ prod.fst) (prod.fst ≫ prod.snd))
          prod.snd ≫ p)
        (prod.lift (prod.lift (prod.fst ≫ prod.fst ≫ prod.snd) (prod.fst ≫ prod.snd))
          prod.snd ≫ p) ≫
      moduleAddHom R N

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The square of additivity in the first variable commutes if and only if `p` is additive in it. -/
lemma addLeftSquare₃_iff :
    addLeftSquare₃ R p ↔ ∀ (U : Cᵒᵖ) (a a' : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B))
      (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
      pairingApp₃ R p U (a + a') b c = pairingApp₃ R p U a b c + pairingApp₃ R p U a' b c := by
  unfold addLeftSquare₃
  rw [eq_iff_forall_prodProd_left]
  simp only [pairingApp₃, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleAddHom]

/-- The square of additivity in the second variable. -/
def addMidSquare₃ : Prop :=
  prod.map (prod.map (𝟙 (moduleSheaf R A)) (moduleAddHom R B)) (𝟙 (moduleSheaf R D)) ≫ p =
    prod.lift
        (prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.fst ≫ prod.snd ≫ prod.fst))
          prod.snd ≫ p)
        (prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.fst ≫ prod.snd ≫ prod.snd))
          prod.snd ≫ p) ≫
      moduleAddHom R N

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The square of additivity in the second variable commutes if and only if `p` is additive in it.
-/
lemma addMidSquare₃_iff :
    addMidSquare₃ R p ↔ ∀ (U : Cᵒᵖ) (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b b' : (sectionsFunctor J U).obj (moduleSheaf R B))
      (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
      pairingApp₃ R p U a (b + b') c = pairingApp₃ R p U a b c + pairingApp₃ R p U a b' c := by
  unfold addMidSquare₃
  rw [eq_iff_forall_prodProd_mid]
  simp only [pairingApp₃, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleAddHom]

/-- The square of additivity in the third variable. -/
def addRightSquare₃ : Prop :=
  prod.map (𝟙 (moduleSheaf R A ⨯ moduleSheaf R B)) (moduleAddHom R D) ≫ p =
    prod.lift
        (prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.fst ≫ prod.snd))
          (prod.snd ≫ prod.fst) ≫ p)
        (prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.fst ≫ prod.snd))
          (prod.snd ≫ prod.snd) ≫ p) ≫
      moduleAddHom R N

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The square of additivity in the third variable commutes if and only if `p` is additive in it. -/
lemma addRightSquare₃_iff :
    addRightSquare₃ R p ↔ ∀ (U : Cᵒᵖ) (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B))
      (c c' : (sectionsFunctor J U).obj (moduleSheaf R D)),
      pairingApp₃ R p U a b (c + c') = pairingApp₃ R p U a b c + pairingApp₃ R p U a b c' := by
  unfold addRightSquare₃
  rw [eq_iff_forall_prodProd_right]
  simp only [pairingApp₃, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleAddHom]

/-- The square of scalars in the first variable. -/
def smulLeftSquare₃ : Prop :=
  prod.map (prod.map (moduleSMulHom R A) (𝟙 (moduleSheaf R B))) (𝟙 (moduleSheaf R D)) ≫ p =
    prod.lift (prod.fst ≫ prod.fst ≫ prod.fst)
        (prod.lift (prod.lift (prod.fst ≫ prod.fst ≫ prod.snd) (prod.fst ≫ prod.snd))
          prod.snd ≫ p) ≫
      moduleSMulHom R N

/-- The square of scalars in the first variable commutes if and only if `p` respects scalars in it.
-/
lemma smulLeftSquare₃_iff :
    smulLeftSquare₃ R p ↔ ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
      (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B))
      (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
      pairingApp₃ R p U (r • a) b c = r • pairingApp₃ R p U a b c := by
  unfold smulLeftSquare₃
  rw [eq_iff_forall_prodProd_left]
  simp only [pairingApp₃, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleSMulHom]

/-- The square of scalars in the second variable. -/
def smulMidSquare₃ : Prop :=
  prod.map (prod.map (𝟙 (moduleSheaf R A)) (moduleSMulHom R B)) (𝟙 (moduleSheaf R D)) ≫ p =
    prod.lift (prod.fst ≫ prod.snd ≫ prod.fst)
        (prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.fst ≫ prod.snd ≫ prod.snd))
          prod.snd ≫ p) ≫
      moduleSMulHom R N

/-- The square of scalars in the second variable commutes if and only if `p` respects scalars in it.
-/
lemma smulMidSquare₃_iff :
    smulMidSquare₃ R p ↔ ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
      (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B))
      (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
      pairingApp₃ R p U a (r • b) c = r • pairingApp₃ R p U a b c := by
  unfold smulMidSquare₃
  rw [eq_iff_forall_prodProd_mid]
  simp only [pairingApp₃, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleSMulHom]
  exact ⟨fun h U r a b c ↦ h U a r b c, fun h U a r b c ↦ h U r a b c⟩

/-- The square of scalars in the third variable. -/
def smulRightSquare₃ : Prop :=
  prod.map (𝟙 (moduleSheaf R A ⨯ moduleSheaf R B)) (moduleSMulHom R D) ≫ p =
    prod.lift (prod.snd ≫ prod.fst)
        (prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.fst ≫ prod.snd))
          (prod.snd ≫ prod.snd) ≫ p) ≫
      moduleSMulHom R N

/-- The square of scalars in the third variable commutes if and only if `p` respects scalars in it.
-/
lemma smulRightSquare₃_iff :
    smulRightSquare₃ R p ↔ ∀ (U : Cᵒᵖ) (r : (sectionsFunctor J U).obj (Sheaf.ringSheaf R))
      (a : (sectionsFunctor J U).obj (moduleSheaf R A))
      (b : (sectionsFunctor J U).obj (moduleSheaf R B))
      (c : (sectionsFunctor J U).obj (moduleSheaf R D)),
      pairingApp₃ R p U a b (r • c) = r • pairingApp₃ R p U a b c := by
  unfold smulRightSquare₃
  rw [eq_iff_forall_prodProd_right]
  simp only [pairingApp₃, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk,
    CategoryTheory.Functor.map_id, types_id_apply, sectionsFunctor_map_moduleSMulHom]
  exact ⟨fun h U r a b c ↦ h U a b r c, fun h U a b r c ↦ h U r a b c⟩

/-- A pairing is trilinear if and only if its six squares commute. -/
lemma isTrilinearPairing_iff_squares :
    IsTrilinearPairing R p ↔ addLeftSquare₃ R p ∧ addMidSquare₃ R p ∧ addRightSquare₃ R p ∧
      smulLeftSquare₃ R p ∧ smulMidSquare₃ R p ∧ smulRightSquare₃ R p := by
  rw [addLeftSquare₃_iff, addMidSquare₃_iff, addRightSquare₃_iff, smulLeftSquare₃_iff,
    smulMidSquare₃_iff, smulRightSquare₃_iff]
  exact ⟨fun h ↦ ⟨h.add_left, h.add_mid, h.add_right, h.smul_left, h.smul_mid, h.smul_right⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

end Squares

end DCAG.SheafOfModules
