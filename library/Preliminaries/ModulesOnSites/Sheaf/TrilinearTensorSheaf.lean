/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TrilinearTensorSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.ModulesOnSites.Sheaf.TrilinearPairing
public import Preliminaries.ModulesOnSites.Sheaf.BilinearSourceNaturality
public import Preliminaries.Tags.StacksAttribute

/-!
# Trilinear pairings and tensor products of three sheaves of modules
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules

universe w v u

namespace CategoryTheory.Sheaf

open _root_.CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section TernaryOperations

variable {A B D E : Sheaf J (Type w)}

/-- The morphism `(A × B) × D ⟶ E` of a natural operation on sections. -/
noncomputable def ternaryOpHom
    (op : ∀ X : Cᵒᵖ, A.obj.obj X → B.obj.obj X → D.obj.obj X → E.obj.obj X)
    (hop : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y) (a : A.obj.obj X) (b : B.obj.obj X) (d : D.obj.obj X),
      E.obj.map g (op X a b d) =
        op Y (A.obj.map g a) (B.obj.map g b) (D.obj.map g d)) :
    (A ⨯ B) ⨯ D ⟶ E :=
  binaryOpHom (A := A ⨯ B) (B := D) (E := E)
    (fun X s d ↦ op X ((Limits.prod.fst : A ⨯ B ⟶ A).hom.app X s)
      ((Limits.prod.snd : A ⨯ B ⟶ B).hom.app X s) d)
    (fun {_ _} g s d ↦ by
      rw [hop g, NatTrans.naturality_apply, NatTrans.naturality_apply])

/-- `ternaryOpHom op hop` sends `((a, b), d)` to `op X a b d`. -/
@[simp]
lemma sectionsFunctor_map_ternaryOpHom (op) (hop) (X : Cᵒᵖ)
    (a : (sectionsFunctor J X).obj A) (b : (sectionsFunctor J X).obj B)
    (d : (sectionsFunctor J X).obj D) :
    (sectionsFunctor J X).map (ternaryOpHom (A := A) (B := B) (D := D) (E := E) op hop)
      (prodObjMk (prodObjMk a b) d) = op X a b d := by
  have h₁ : (Limits.prod.fst : A ⨯ B ⟶ A).hom.app X (prodObjMk a b) = a :=
    map_fst_prodObjMk (P := sectionsFunctor J X) a b
  have h₂ : (Limits.prod.snd : A ⨯ B ⟶ B).hom.app X (prodObjMk a b) = b :=
    map_snd_prodObjMk (P := sectionsFunctor J X) a b
  rw [ternaryOpHom, sectionsFunctor_map_binaryOpHom, h₁, h₂]

end TernaryOperations

end CategoryTheory.Sheaf

namespace DCAG.SheafOfModules

/-! ### Linear maps out of a double tensor product -/

section Aux

open scoped TensorProduct

variable {R : Type w} [CommRing R] {M N P Q : Type w} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- A linear map from `(M ⊗ N) ⊗ P` is additive in the first factor. -/
private lemma map_add_tmul_tmul (g : ((M ⊗[R] N) ⊗[R] P) →ₗ[R] Q) (m m' : M) (n : N) (p : P) :
    g (((m + m') ⊗ₜ[R] n) ⊗ₜ[R] p) = g ((m ⊗ₜ[R] n) ⊗ₜ[R] p) + g ((m' ⊗ₜ[R] n) ⊗ₜ[R] p) := by
  rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add]

/-- A linear map from `(M ⊗ N) ⊗ P` is additive in the second factor. -/
private lemma map_tmul_add_tmul (g : ((M ⊗[R] N) ⊗[R] P) →ₗ[R] Q) (m : M) (n n' : N) (p : P) :
    g ((m ⊗ₜ[R] (n + n')) ⊗ₜ[R] p) = g ((m ⊗ₜ[R] n) ⊗ₜ[R] p) + g ((m ⊗ₜ[R] n') ⊗ₜ[R] p) := by
  rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]

/-- A linear map from `(M ⊗ N) ⊗ P` is additive in the third factor. -/
private lemma map_tmul_tmul_add (g : ((M ⊗[R] N) ⊗[R] P) →ₗ[R] Q) (m : M) (n : N) (p p' : P) :
    g ((m ⊗ₜ[R] n) ⊗ₜ[R] (p + p')) = g ((m ⊗ₜ[R] n) ⊗ₜ[R] p) + g ((m ⊗ₜ[R] n) ⊗ₜ[R] p') := by
  rw [TensorProduct.tmul_add, map_add]

/-- A linear map from `(M ⊗ N) ⊗ P` respects scalars in the first factor. -/
private lemma map_smul_tmul_tmul (g : ((M ⊗[R] N) ⊗[R] P) →ₗ[R] Q) (r : R) (m : M) (n : N)
    (p : P) : g (((r • m) ⊗ₜ[R] n) ⊗ₜ[R] p) = r • g ((m ⊗ₜ[R] n) ⊗ₜ[R] p) := by
  rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul]

/-- A linear map from `(M ⊗ N) ⊗ P` respects scalars in the second factor. -/
private lemma map_tmul_smul_tmul (g : ((M ⊗[R] N) ⊗[R] P) →ₗ[R] Q) (r : R) (m : M) (n : N)
    (p : P) : g ((m ⊗ₜ[R] (r • n)) ⊗ₜ[R] p) = r • g ((m ⊗ₜ[R] n) ⊗ₜ[R] p) := by
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul]

/-- A linear map from `(M ⊗ N) ⊗ P` respects scalars in the third factor. -/
private lemma map_tmul_tmul_smul (g : ((M ⊗[R] N) ⊗[R] P) →ₗ[R] Q) (r : R) (m : M) (n : N)
    (p : P) : g ((m ⊗ₜ[R] n) ⊗ₜ[R] (r • p)) = r • g ((m ⊗ₜ[R] n) ⊗ₜ[R] p) := by
  rw [TensorProduct.tmul_smul, map_smul]

variable (f : M → N → P → Q)
  (ha₁ : ∀ (m m' : M) (n : N) (p : P), f (m + m') n p = f m n p + f m' n p)
  (hs₁ : ∀ (r : R) (m : M) (n : N) (p : P), f (r • m) n p = r • f m n p)
  (ha₂ : ∀ (m : M) (n n' : N) (p : P), f m (n + n') p = f m n p + f m n' p)
  (hs₂ : ∀ (r : R) (m : M) (n : N) (p : P), f m (r • n) p = r • f m n p)
  (ha₃ : ∀ (m : M) (n : N) (p p' : P), f m n (p + p') = f m n p + f m n p')
  (hs₃ : ∀ (r : R) (m : M) (n : N) (p : P), f m n (r • p) = r • f m n p)

/-- The linear map `M ⊗ N → Hom(P, Q)` of a trilinear map. -/
def triLiftAux : (M ⊗[R] N) →ₗ[R] P →ₗ[R] Q :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun (m : M) (n : N) ↦
      ({ toFun := f m n, map_add' := ha₃ m n, map_smul' := fun r p ↦ hs₃ r m n p } :
        P →ₗ[R] Q))
    (fun m m' n ↦ LinearMap.ext fun p ↦ ha₁ m m' n p)
    (fun r m n ↦ LinearMap.ext fun p ↦ hs₁ r m n p)
    (fun m n n' ↦ LinearMap.ext fun p ↦ ha₂ m n n' p)
    (fun r m n ↦ LinearMap.ext fun p ↦ hs₂ r m n p))

/-- The linear map `(M ⊗ N) ⊗ P → Q` of a trilinear map. -/
def triLift : ((M ⊗[R] N) ⊗[R] P) →ₗ[R] Q :=
  TensorProduct.lift (triLiftAux f ha₁ hs₁ ha₂ hs₂ ha₃ hs₃)

/-- `triLift` sends `(m ⊗ n) ⊗ p` to `f m n p`. -/
@[simp]
lemma triLift_tmul_tmul (m : M) (n : N) (p : P) :
    triLift f ha₁ hs₁ ha₂ hs₂ ha₃ hs₃ ((m ⊗ₜ[R] n) ⊗ₜ[R] p) = f m n p := rfl

end Aux

/-! ### Trilinear pairings and the double objectwise tensor product -/

section PresheafTensor

open scoped TensorProduct

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {hO : Presheaf.IsSheaf J
    (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf O)}
  {A B D N : SheafOfModules.{w} (commRingSheaf J O hO)}

/-- The pairing `(a, b, c) ↦ t((a ⊗ b) ⊗ c)` of a morphism `t`. -/
def pairingOfTensorHom₃ (t : (A.val ⊗ B.val) ⊗ D.val ⟶ N.val) :
    (moduleSheaf (commRingSheaf J O hO) A ⨯ moduleSheaf (commRingSheaf J O hO) B) ⨯
        moduleSheaf (commRingSheaf J O hO) D ⟶
      moduleSheaf (commRingSheaf J O hO) N :=
  ternaryOpHom (fun U (a : A.val.obj U) (b : B.val.obj U) (c : D.val.obj U) ↦
      t.app U ((a ⊗ₜ[(O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) ⊗ₜ c))
    (fun {U _} g a b c ↦ (PresheafOfModules.naturality_apply t g
      ((a ⊗ₜ[(O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) ⊗ₜ c)).symm)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- `pairingOfTensorHom₃ t` sends `(a, b, c)` to `t((a ⊗ b) ⊗ c)`. -/
@[simp]
lemma pairingApp₃_pairingOfTensorHom₃ (t : (A.val ⊗ B.val) ⊗ D.val ⟶ N.val) (U : Cᵒᵖ)
    (a : A.val.obj U) (b : B.val.obj U) (c : D.val.obj U) :
    pairingApp₃ (commRingSheaf J O hO) (pairingOfTensorHom₃ t) U a b c =
      t.app U ((a ⊗ₜ[(O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) ⊗ₜ c) :=
  sectionsFunctor_map_ternaryOpHom
    (A := moduleSheaf (commRingSheaf J O hO) A)
    (B := moduleSheaf (commRingSheaf J O hO) B)
    (D := moduleSheaf (commRingSheaf J O hO) D)
    (E := moduleSheaf (commRingSheaf J O hO) N) _ _ U a b c

/-- `pairingOfTensorHom₃ t` is trilinear. -/
lemma isTrilinearPairing_pairingOfTensorHom₃ (t : (A.val ⊗ B.val) ⊗ D.val ⟶ N.val) :
    IsTrilinearPairing (commRingSheaf J O hO) (pairingOfTensorHom₃ t) where
  add_left U a a' b c := (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).trans
    ((map_add_tmul_tmul (t.app U).hom a a' b c).trans
      (congrArg₂ (· + ·) (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).symm
        (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).symm))
  add_mid U a b b' c := (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).trans
    ((map_tmul_add_tmul (t.app U).hom a b b' c).trans
      (congrArg₂ (· + ·) (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).symm
        (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).symm))
  add_right U a b c c' := (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).trans
    ((map_tmul_tmul_add (t.app U).hom a b c c').trans
      (congrArg₂ (· + ·) (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).symm
        (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).symm))
  smul_left U r a b c := (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).trans
    ((map_smul_tmul_tmul (t.app U).hom r a b c).trans
      (congrArg (HSMul.hSMul (α := (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U) r)
        (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).symm))
  smul_mid U r a b c := (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).trans
    ((map_tmul_smul_tmul (t.app U).hom r a b c).trans
      (congrArg (HSMul.hSMul (α := (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U) r)
        (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).symm))
  smul_right U r a b c := (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).trans
    ((map_tmul_tmul_smul (t.app U).hom r a b c).trans
      (congrArg (HSMul.hSMul (α := (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U) r)
        (pairingApp₃_pairingOfTensorHom₃ t U _ _ _).symm))

/-- The morphism from the presheaf `(A ⊗ B) ⊗ D` of a trilinear pairing. -/
def tensorHomOfPairing₃
    {p : (moduleSheaf (commRingSheaf J O hO) A ⨯ moduleSheaf (commRingSheaf J O hO) B) ⨯
      moduleSheaf (commRingSheaf J O hO) D ⟶ moduleSheaf (commRingSheaf J O hO) N}
    (hp : IsTrilinearPairing (commRingSheaf J O hO) p) :
    (A.val ⊗ B.val) ⊗ D.val ⟶ N.val where
  app U := ModuleCat.ofHom
    (triLift (fun (a : A.val.obj U) (b : B.val.obj U) (c : D.val.obj U) ↦
        pairingApp₃ (commRingSheaf J O hO) p U a b c)
      (hp.add_left U) (hp.smul_left U) (hp.add_mid U) (hp.smul_mid U) (hp.add_right U)
      (hp.smul_right U))
  naturality {U _} g := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c ↦ ?_
    exact (pairingApp₃_naturality (commRingSheaf J O hO) p g a b c).symm

/-- `tensorHomOfPairing₃ hp` sends `(a ⊗ b) ⊗ c` to `p(a, b, c)`. -/
@[simp]
lemma tensorHomOfPairing₃_app_tmul_tmul
    {p : (moduleSheaf (commRingSheaf J O hO) A ⨯ moduleSheaf (commRingSheaf J O hO) B) ⨯
      moduleSheaf (commRingSheaf J O hO) D ⟶ moduleSheaf (commRingSheaf J O hO) N}
    (hp : IsTrilinearPairing (commRingSheaf J O hO) p) (U : Cᵒᵖ)
    (a : A.val.obj U) (b : B.val.obj U) (c : D.val.obj U) :
    (tensorHomOfPairing₃ hp).app U
        ((a ⊗ₜ[(O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) ⊗ₜ c) =
      pairingApp₃ (commRingSheaf J O hO) p U a b c := rfl

/-- Trilinear pairings are morphisms from the presheaf `(A ⊗ B) ⊗ D`. -/
def trilinearEquivPresheafTensorHom :
    { p : (moduleSheaf (commRingSheaf J O hO) A ⨯ moduleSheaf (commRingSheaf J O hO) B) ⨯
        moduleSheaf (commRingSheaf J O hO) D ⟶ moduleSheaf (commRingSheaf J O hO) N //
      IsTrilinearPairing (commRingSheaf J O hO) p } ≃ ((A.val ⊗ B.val) ⊗ D.val ⟶ N.val) where
  toFun p := tensorHomOfPairing₃ p.2
  invFun t := ⟨pairingOfTensorHom₃ t, isTrilinearPairing_pairingOfTensorHom₃ t⟩
  left_inv p := Subtype.ext (pairing₃_ext _ fun U a b c ↦
    pairingApp₃_pairingOfTensorHom₃ (tensorHomOfPairing₃ p.2) U a b c)
  right_inv t := PresheafOfModules.hom_ext fun U ↦
    ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c ↦
      pairingApp₃_pairingOfTensorHom₃ t U a b c

end PresheafTensor

/-! ### Trilinear pairings and the double tensor product sheaf -/

section TensorSheaf

attribute [local instance] monoidalCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A : Cᵒᵖ ⥤ CommRingCat.{w}} {hA : Presheaf.IsSheaf J
    (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A)}
  {F G H N : SheafOfModules.{w} (commRingSheaf J A hA)}

omit [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- Sheafification inverts the unit of sheafification. -/
lemma isIso_sheafification_map_sheafificationForgetAdjunction_unit (R : Sheaf J CommRingCat.{w})
    (P : _root_.PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
    IsIso ((_root_.PresheafOfModules.sheafification
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).unit.app P)) := by
  rw [← DCAG.SheafOfModules.Tensor.isIso_sheafification_map_iff,
    DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app, Functor.map_comp]
  infer_instance

omit [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The sheafification of the presheaf `(F ⊗ G) ⊗ H` is the sheaf `(F ⊗ G) ⊗ H`. -/
def sheafifyDoubleTensorIso :
    (TensorSheafification.sheafify A hA).obj ((F.val ⊗ G.val) ⊗ H.val) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ (A) (forget₂ CommRingCat RingCat) (hA)⟩).obj
        (((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ (A) (forget₂ CommRingCat RingCat) (hA)⟩).obj
            (F)).obj (G))))).obj (H)) :=
  @asIso _ _ _ _ ((TensorSheafification.sheafify A hA).map
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
        ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ (A) (forget₂ CommRingCat RingCat) (hA)⟩).unit.app
          (F.val ⊗ G.val) ▷ H.val))
    (TensorSheafification.isIso_sheafify_map_whiskerRight A hA _ H.val
      (isIso_sheafification_map_sheafificationForgetAdjunction_unit _ _)) ≪≫
    (DCAG.SheafOfModules.Tensor.sheafificationIso
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ (A) (forget₂ CommRingCat RingCat) (hA)⟩).app _

/-- Morphisms from the sheaf `(F ⊗ G) ⊗ H` are those from the presheaf. -/
def doubleTensorSheafHomEquivPresheafTensorHom :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ (A) (forget₂ CommRingCat RingCat) (hA)⟩).obj
      (((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ (A) (forget₂ CommRingCat RingCat) (hA)⟩).obj
          (F)).obj (G))))).obj (H)) ⟶ N) ≃
      ((F.val ⊗ G.val) ⊗ H.val ⟶ N.val) :=
  ((sheafifyDoubleTensorIso (F := F) (G := G) (H := H)).symm.homCongr (Iso.refl N)).trans
    ((PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A hA) (𝟙 _)).homEquiv
      ((F.val ⊗ G.val) ⊗ H.val) N)

/-- Trilinear pairings are morphisms from the sheaf `(F ⊗ G) ⊗ H`. -/
def trilinearEquivTensorSheafHom :
    { p : (moduleSheaf (commRingSheaf J A hA) F ⨯ moduleSheaf (commRingSheaf J A hA) G) ⨯
        moduleSheaf (commRingSheaf J A hA) H ⟶ moduleSheaf (commRingSheaf J A hA) N //
      IsTrilinearPairing (commRingSheaf J A hA) p } ≃
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ (A) (forget₂ CommRingCat RingCat) (hA)⟩).obj
          (((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ (A) (forget₂ CommRingCat RingCat) (hA)⟩).obj
              (F)).obj (G))))).obj (H)) ⟶ N) :=
  (trilinearEquivPresheafTensorHom (hO := hA)).trans
    (doubleTensorSheafHomEquivPresheafTensorHom (F := F) (G := G) (H := H) (N := N)).symm

end TensorSheaf

end DCAG.SheafOfModules
