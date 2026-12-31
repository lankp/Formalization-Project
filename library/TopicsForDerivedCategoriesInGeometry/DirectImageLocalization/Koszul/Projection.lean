/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackUnitComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BraidedPull
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Quot.SmallEtaleDerivedTensorPairingSheafHom
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.BaseLinear

/-!
# Koszul objects and derived direct images

Let `R` be the ring of global functions of an affine scheme, and let `g : Y' ⟶ Y` and
`f : Y ⟶ Spec R` be morphisms of algebraic spaces.  For `K ∈ D(R)` and `M ∈ D(Y')` the projection
formula gives a morphism `Lf^*K ⊗^L Rg_*M ⟶ Rg_*(L(f ∘ g)^*K ⊗^L M)`, natural in `K` and `M`.  For
`K = R` it is the identity of `Rg_*M`.  Hence it identifies `Rg_*(ι_M)` with `ι_{Rg_*M}` and
`Rg_*(π_M)` with `π_{Rg_*M}`.  If `g` is quasi-compact and quasi-separated and `M ∈ D_qc(Y')`, then
it is an isomorphism.

## Main definitions

* `DCAG.DirectImageLocalization.pullAffineProjection`: the morphism
  `Lf^*K ⊗^L Rg_*M ⟶ Rg_*(L(f ∘ g)^*K ⊗^L M)`.

## Main results

* `DCAG.IntegralTransform.tensorLeftUnitor_hom_app_push`: the projection formula for the
  structure sheaf is the identity.
* `DCAG.DirectImageLocalization.exists_iso_push_koszul`: the compatibility of `ι` and `π`
  with `Rg_*`.

## References

* [Lan26m] P. Lank, Lemma 2.16.
* [Stacks] The Stacks Project, Tags 07A4 and 08IN.

## Tags

projection formula, Koszul complex, derived direct image
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory DerivedCategory.DerivedTensor
open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)

namespace DCAG.IntegralTransform

/-- The projection morphism is adjoint to the composite of `Lg^*(A ⊗^L Rg_*M) ≅ Lg^*A ⊗^L Lg^*Rg_*M`
and the counit `Lg^*Rg_*M ⟶ M`. -/
theorem projectionFormulaMapSnd_eq_homEquiv (A : D B S hS Y) (M : D B S hS Y') :
    projectionFormulaMapSnd g A M = (pullPushAdj g).homEquiv _ _
      ((smallEtaleDerivedPullbackTensorIso g).hom.app (A, (push g).obj M) ≫
        ((tensor Y').obj ((pull g).obj A)).map ((pullPushAdj g).counit.app M)) := by
  refine congrArg ((pullPushAdj g).homEquiv _ _) (congrArg (_ ≫ ·) ?_)
  exact (congrArg (fun m ↦ NatTrans.app m _ ≫ _)
    (CategoryTheory.Functor.map_id (tensor Y') ((pull g).obj A))).trans (Category.id_comp _)

/-- Let `L ⊣ R`, and let `δ K : L (T K) ⟶ F (L K)` be compatible with `T ⟶ 𝟭`, `F ⟶ T'` and
`T' ⟶ 𝟭`.  Then the adjoint of `δ (R M) ≫ F ε` followed by `F M ⟶ T' M ⟶ M` is `T (R M) ⟶ R M`. -/
private theorem homEquiv_comp_map_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞}
    (adj : L ⊣ R) {T : 𝒞 ⥤ 𝒞} {T' F : 𝒟 ⥤ 𝒟} (l : T ⟶ 𝟭 𝒞) (l' : T' ⟶ 𝟭 𝒟) (v : F ⟶ T')
    (M : 𝒟) (δ : L.obj (T.obj (R.obj M)) ⟶ F.obj (L.obj (R.obj M)))
    (h : δ ≫ v.app _ ≫ l'.app _ = L.map (l.app (R.obj M))) :
    adj.homEquiv _ _ (δ ≫ F.map (adj.counit.app M)) ≫ R.map (v.app M ≫ l'.app M) =
      l.app (R.obj M) := by
  have h' : F.map (adj.counit.app M) ≫ v.app M ≫ l'.app M =
      (v.app _ ≫ l'.app _) ≫ adj.counit.app M := by
    have := (v ≫ l').naturality (adj.counit.app M)
    rwa [NatTrans.comp_app, NatTrans.comp_app] at this
  rw [← adj.homEquiv_naturality_right, Category.assoc, h', ← Category.assoc δ, h]
  exact (adj.homEquiv _ _).eq_symm_apply.1 (adj.homEquiv_counit _ _ _).symm

private theorem eq_of_comp_eq_id {𝒞 : Type*} [Category 𝒞] {X Y Z W : 𝒞} (s : X ≅ Y) {d : Y ⟶ Z}
    {v : Z ⟶ W} {l : W ⟶ X} {c : X ⟶ W} {m : Y ⟶ X} (h : s.hom ≫ d ≫ v = c) (h₁ : c ≫ l = 𝟙 X)
    (h₂ : s.hom ≫ m = 𝟙 X) : d ≫ v ≫ l = m := by
  rw [← cancel_epi s.hom, h₂, ← h₁, ← h, Category.assoc, Category.assoc]

/-- The unit law `𝒪_X ⊗^L K ≅ K` is inverse to AxiomMath's isomorphism `K ≅ 𝒪_X ⊗^L K`. -/
theorem smallEtaleDerivedTensorStructureIso_hom_comp (X : AlgebraicSpaces B S hS)
    (K : D B S hS X) :
    (smallEtaleDerivedTensorStructureIso X K).hom ≫ (tensorLeftUnitor X).hom.app K = 𝟙 K := by
  let := Mates.monoidalD X
  let := Mates.symmetricD X
  have h := SymmetricCategory.symmetry K (structureObj X)
  rw [Mates.braiding_symmetricD, Mates.braiding_symmetricD] at h
  let T := smallEtaleDerivedTensorProduct B S hS X
  change ((T.unitNatIso.app K).inv ≫ (T.braiding K _).hom) ≫
    (T.braiding _ K).hom ≫ (T.unitNatIso.app K).hom = 𝟙 K
  rw [Category.assoc]
  exact (congrArg ((T.unitNatIso.app K).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (T.unitNatIso.app K).hom) h).trans (Category.id_comp _)))).trans
      (T.unitNatIso.app K).inv_hom_id

/-- The isomorphism `Lg^*(𝒪_Y ⊗^L K) ≅ Lg^*𝒪_Y ⊗^L Lg^*K` is compatible with the unit laws. -/
theorem pullTensorIso_comp_tensorLeftUnitor (K : D B S hS Y) :
    (smallEtaleDerivedPullbackTensorIso g).hom.app (structureObj Y, K) ≫
        ((tensor Y').map (smallEtaleDerivedPullbackUnitIso B S hS g).hom).app ((pull g).obj K) ≫
          (tensorLeftUnitor Y').hom.app ((pull g).obj K) =
      (pull g).map ((tensorLeftUnitor Y).hom.app K) := by
  have h := smallEtaleDerivedPullbackTensorIso_structureIso g K
  have h₁ := smallEtaleDerivedTensorStructureIso_hom_comp Y' ((pull g).obj K)
  have h₂ := (Functor.map_comp (pull g) _ _).symm.trans ((congrArg (pull g).map
    (smallEtaleDerivedTensorStructureIso_hom_comp Y K)).trans (CategoryTheory.Functor.map_id _ _))
  exact eq_of_comp_eq_id ((pull g).mapIso (smallEtaleDerivedTensorStructureIso Y K)) h h₁ h₂

/-- For the structure sheaf the projection morphism is the identity: the unit law
`𝒪_Y ⊗^L Rg_*M ≅ Rg_*M` is the projection morphism `𝒪_Y ⊗^L Rg_*M ⟶ Rg_*(Lg^*𝒪_Y ⊗^L M)` followed by
`Lg^*𝒪_Y ≅ 𝒪_{Y'}` and the unit law of `M`. -/
theorem projectionFormulaMapSnd_structureObj_comp (M : D B S hS Y') :
    projectionFormulaMapSnd g (structureObj Y) M ≫ (push g).map
        (((tensor Y').map (smallEtaleDerivedPullbackUnitIso B S hS g).hom).app M ≫
          (tensorLeftUnitor Y').hom.app M) = (tensorLeftUnitor Y).hom.app ((push g).obj M) := by
  rw [projectionFormulaMapSnd_eq_homEquiv]
  refine homEquiv_comp_map_eq (pullPushAdj g) (tensorLeftUnitor Y).hom (tensorLeftUnitor Y').hom
    ((tensor Y').map (smallEtaleDerivedPullbackUnitIso B S hS g).hom) M _ ?_
  exact pullTensorIso_comp_tensorLeftUnitor g ((push g).obj M)

end DCAG.IntegralTransform

namespace DCAG.DirectImageLocalization

variable {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)] (f : Y ⟶ Affine.space U)

/-- The isomorphism `Lg^*Lf^*K ≅ L(f ∘ g)^*K`, natural in `K ∈ D(R)`. -/
def pullAffineCompIso : pullAffine f ⋙ pull g ≅ pullAffine (g ≫ f) :=
  Functor.isoWhiskerLeft (Affine.derivedAssociated U)
    (smallEtaleDerivedModulePullbackCompIso B S hS g f)

/-- Two commutative squares, with morphisms in the image of a functor. -/
private theorem comp_comp_eq_map_comp_comp {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    {X₁ X₂ X₃ : 𝒞} {Y₁ Y₂ Z : 𝒟} {w : X₁ ⟶ X₂} {v : X₂ ⟶ X₃} {c₁ : F.obj X₁ ⟶ Y₁}
    {c₂ : F.obj X₂ ⟶ Y₂} {w' : Y₁ ⟶ Y₂} {v' : Y₂ ⟶ Z} {v'' : F.obj X₃ ⟶ Z}
    (h₁ : F.map w ≫ c₂ = c₁ ≫ w') (h₂ : c₂ ≫ v' = F.map v ≫ v'') :
    c₁ ≫ w' ≫ v' = F.map (w ≫ v) ≫ v'' := by
  rw [← reassoc_of% h₁, h₂, F.map_comp, Category.assoc]

/-- The isomorphism `Lg^*Lf^*R ≅ L(f ∘ g)^*R` is compatible with the isomorphisms of `Lf^*R`,
`Lg^*𝒪_Y` and `L(f ∘ g)^*R` with the structure sheaves. -/
theorem pullAffineCompIso_hom_app_comp :
    (pullAffineCompIso g f).hom.app (𝟙_ _) ≫ (pullAffineUnitIso (g ≫ f)).hom =
      (pull g).map (pullAffineUnitIso f).hom ≫ (smallEtaleDerivedPullbackUnitIso B S hS g).hom := by
  let w := (Affine.derivedAssociated U).mapIso (unitIso _) ≪≫
    representedAffineDerivedAssociatedSingleUnitIso B S hS U 0
  have h₁ := (smallEtaleDerivedModulePullbackCompIso B S hS g f).hom.naturality w.hom
  have h₂ := smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp g f
  exact comp_comp_eq_map_comp_comp (pull g) h₁ h₂

/-- The image of a commutative square under a functor to a category of functors. -/
private theorem tensor_map_square {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    (T : 𝒞 ⥤ 𝒟 ⥤ ℰ) {X X' Z Z' : 𝒞} {a : X ⟶ X'} {b : Z ⟶ Z'} {k : X ⟶ Z} {k' : X' ⟶ Z'}
    (h : a ≫ k' = k ≫ b) (M : 𝒟) :
    (T.map a).app M ≫ (T.map k').app M = (T.map k).app M ≫ (T.map b).app M := by
  rw [← NatTrans.comp_app, ← T.map_comp, h, T.map_comp, NatTrans.comp_app]

private theorem projection_unit_aux {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (G : 𝒟 ⥤ 𝒞)
    {A A' : 𝒞} {X X' Z Z' N : 𝒟} {v : A ⟶ A'} {p : A ⟶ G.obj X} {p' : A' ⟶ G.obj X'}
    {v' : X ⟶ X'} {l : A' ⟶ G.obj N} {w : X' ⟶ Z'} {l' : Z' ⟶ N} {c : X ⟶ Z} {v'' : Z ⟶ Z'}
    (h₁ : v ≫ p' = p ≫ G.map v') (h₂ : p' ≫ G.map (w ≫ l') = l) (h₃ : c ≫ v'' = v' ≫ w) :
    (p ≫ G.map c) ≫ G.map (v'' ≫ l') = v ≫ l := by
  rw [← h₂, reassoc_of% h₁, Category.assoc, ← G.map_comp, ← G.map_comp, reassoc_of% h₃]

/-- The morphism `Lf^*K ⊗^L Rg_*M ⟶ Rg_*(L(f ∘ g)^*K ⊗^L M)` of the projection formula. -/
def pullAffineProjection (K : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)))
    (M : D B S hS Y') :
    ((tensor Y).obj ((pullAffine f).obj K)).obj ((push g).obj M) ⟶
      (push g).obj (((tensor Y').obj ((pullAffine (g ≫ f)).obj K)).obj M) :=
  projectionFormulaMapSnd g ((pullAffine f).obj K) M ≫
    (push g).map (((tensor Y').map ((pullAffineCompIso g f).hom.app K)).app M)

/-- The morphism `Lf^*K ⊗^L Rg_*M ⟶ Rg_*(L(f ∘ g)^*K ⊗^L M)` is natural in `K`. -/
theorem pullAffineProjection_naturality_left
    {K K' : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} (a : K ⟶ K')
    (M : D B S hS Y') :
    ((tensor Y).map ((pullAffine f).map a)).app ((push g).obj M) ≫ pullAffineProjection g f K' M =
      pullAffineProjection g f K M ≫
        (push g).map (((tensor Y').map ((pullAffine (g ≫ f)).map a)).app M) :=
  Functor.comp_map_eq_of_squares (push g)
    (projectionFormulaMapSnd_naturality_left g ((pullAffine f).map a) M)
    (tensor_map_square (tensor Y') ((pullAffineCompIso g f).hom.naturality a) M)

/-- The morphism `Lf^*K ⊗^L Rg_*M ⟶ Rg_*(L(f ∘ g)^*K ⊗^L M)` is natural in `M`. -/
theorem pullAffineProjection_naturality_right
    (K : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) {M M' : D B S hS Y'}
    (m : M ⟶ M') :
    ((tensor Y).obj ((pullAffine f).obj K)).map ((push g).map m) ≫ pullAffineProjection g f K M' =
      pullAffineProjection g f K M ≫
        (push g).map (((tensor Y').obj ((pullAffine (g ≫ f)).obj K)).map m) :=
  Functor.comp_map_eq_of_squares (push g) (projectionFormulaMapSnd_naturality_right g _ m)
    (((tensor Y').map ((pullAffineCompIso g f).hom.app K)).naturality m)

/-- For `K = R` the morphism `Lf^*K ⊗^L Rg_*M ⟶ Rg_*(L(f ∘ g)^*K ⊗^L M)` is the identity of
`Rg_*M`. -/
theorem pullAffineProjection_unit_comp (M : D B S hS Y') :
    pullAffineProjection g f (𝟙_ _) M ≫
        (push g).map ((tensorPullAffineUnitIso (g ≫ f)).hom.app M) =
      (tensorPullAffineUnitIso f).hom.app ((push g).obj M) := by
  have h₁ := projectionFormulaMapSnd_naturality_left g (pullAffineUnitIso f).hom M
  have h₂ := projectionFormulaMapSnd_structureObj_comp g M
  have h₃ := tensor_map_square (tensor Y') (pullAffineCompIso_hom_app_comp g f) M
  exact projection_unit_aux (push g) h₁ h₂ h₃

/-- The compatibility with morphisms out of the unit. -/
private theorem map_inv_comp_comp_inv {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (G : 𝒟 ⥤ 𝒞)
    {A A' : 𝒞} {X X' N : 𝒟} (s : X ≅ N) (t : A ≅ G.obj N) (q : A' ≅ G.obj X')
    {p : A ⟶ G.obj X} {a : A ⟶ A'} {b : X ⟶ X'} (h : p ≫ G.map s.hom = t.hom)
    (h' : a ≫ q.hom = p ≫ G.map b) : G.map (s.inv ≫ b) ≫ q.inv = t.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h', Iso.eq_inv_comp, ← h, Category.assoc, ← G.map_comp,
    Iso.hom_inv_id_assoc]

/-- The compatibility with morphisms to the unit. -/
private theorem inv_comp_comp_hom {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (G : 𝒟 ⥤ 𝒞)
    {A A' : 𝒞} {X X' N : 𝒟} (s : X ≅ N) (t : A ≅ G.obj N) (q : A' ≅ G.obj X')
    {p : A ⟶ G.obj X} {a : A' ⟶ A} {b : X' ⟶ X} (h : p ≫ G.map s.hom = t.hom)
    (h' : a ≫ p = q.hom ≫ G.map b) : q.inv ≫ a ≫ t.hom = G.map (b ≫ s.hom) := by
  rw [Iso.inv_comp_eq, ← h, reassoc_of% h', G.map_comp]

/-- The morphism of the projection formula, on the objects of `D_qc(Y')`, as a natural
transformation. -/
def pullAffineProjectionNatTrans
    (K : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) :
    (Dqc Y').ι ⋙ push g ⋙ (tensor Y).obj ((pullAffine f).obj K) ⟶
      (Dqc Y').ι ⋙ (tensor Y').obj ((pullAffine (g ≫ f)).obj K) ⋙ push g where
  app M := pullAffineProjection g f K M.obj
  naturality _ _ m := pullAffineProjection_naturality_right g f K m.hom

/-- For `g` quasi-compact and quasi-separated, the morphism of the projection formula is an
isomorphism on `D_qc(Y')` ([Stacks, Tag 08IN]). -/
theorem isIso_pullAffineProjectionNatTrans (hg : IsQuasiCompact B S hS g.hom)
    (hg' : IsQuasiSeparated B S hS g.hom)
    (K : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) :
    IsIso (pullAffineProjectionNatTrans g f K) := by
  have (M : (Dqc Y').FullSubcategory) : IsIso ((pullAffineProjectionNatTrans g f K).app M) :=
    IsIso.comp_isIso' (isIso_smallEtaleProjectionFormulaMapSnd B S hS g hg hg' _
      (dqc_pull f _ (Affine.dqc_derivedAssociated U K)) _ M.property)
      (((push g).mapIso (((tensor Y').mapIso ((pullAffineCompIso g f).app K)).app M.obj)).isIso_hom)
  exact NatIso.isIso_of_isIso_app _

/-- **Lemma 2.16** (`lem:koszul`), (3): let `g : Y' ⟶ Y` be quasi-compact and quasi-separated.  For
`P` one of `K_n` and `K_n^∨` there is an isomorphism `Rg_*(L(f ∘ g)^*P ⊗^L M) ≅ Lf^*P ⊗^L Rg_*M`,
natural in `M ∈ D_qc(Y')`.  These isomorphisms identify `Rg_*(ι_M)` with `ι_{Rg_*M}` and `Rg_*(π_M)`
with `π_{Rg_*M}`.

Source statement: "Let $g\colon Y^\prime \to Y$ be a quasi-compact quasi-separated morphism of
algebraic spaces and $P$ one of $K_n$ and $K_n^\vee$. We form $\iota$ and $\pi$ on $Y^\prime$ with
respect to $f \circ g$. Pick $M \in D_{\operatorname{qc}}(Y^\prime)$. Then there exists an
isomorphism $\mathbf{R}g_\ast(\mathbf{L}(f \circ g)^\ast P \otimes^{\mathbf{L}} M) \cong
\mathbf{L}f^\ast P \otimes^{\mathbf{L}} \mathbf{R}g_\ast M$ that is natural in $M$. These
isomorphisms identify $\mathbf{R}g_\ast(\iota_M)$ with $\iota_{\mathbf{R}g_\ast M}$ and
$\mathbf{R}g_\ast(\pi_M)$ with $\pi_{\mathbf{R}g_\ast M}$."

Here `K_n` and `K_n^∨` are formed with the derived tensor product of `D(R)`; `K_n` is represented by
the Koszul complex (`DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`).  The statement is
for any sequence `x`; the printed one is that for `x₁ⁿ, …, x_qⁿ`.  Neither `R` nor `Y` need be
Noetherian. -/
@[paper Lan26m "lem:koszul-projection"]
theorem exists_iso_push_koszul (hg : IsQuasiCompact B S hS g.hom)
    (hg' : IsQuasiSeparated B S hS g.hom) (x : List Γ((toScheme B S hS).obj U, ⊤)) :
    (∃ e : (Dqc Y').ι ⋙ (tensor Y').obj ((pullAffine (g ≫ f)).obj
          (DerivedCategory.Koszul.obj x)) ⋙ push g ≅
        (Dqc Y').ι ⋙ push g ⋙ (tensor Y).obj ((pullAffine f).obj (DerivedCategory.Koszul.obj x)),
      ∀ M, (push g).map ((koszulι (g ≫ f) x).app M.obj) ≫ e.hom.app M =
        (koszulι f x).app ((push g).obj M.obj)) ∧
    ∃ e : (Dqc Y').ι ⋙ (tensor Y').obj ((pullAffine (g ≫ f)).obj
          (DerivedCategory.Koszul.dualObj x)) ⋙ push g ≅
        (Dqc Y').ι ⋙ push g ⋙
          (tensor Y).obj ((pullAffine f).obj (DerivedCategory.Koszul.dualObj x)),
      ∀ M, e.hom.app M ≫ (koszulπ f x).app ((push g).obj M.obj) =
        (push g).map ((koszulπ (g ≫ f) x).app M.obj) := by
  have h₁ := isIso_pullAffineProjectionNatTrans g f hg hg' (DerivedCategory.Koszul.obj x)
  have h₂ := isIso_pullAffineProjectionNatTrans g f hg hg' (DerivedCategory.Koszul.dualObj x)
  refine ⟨⟨(asIso (pullAffineProjectionNatTrans g f _)).symm, fun M ↦ ?_⟩,
    (asIso (pullAffineProjectionNatTrans g f _)).symm, fun M ↦ ?_⟩
  · exact map_inv_comp_comp_inv (push g) ((tensorPullAffineUnitIso (g ≫ f)).app M.obj)
      ((tensorPullAffineUnitIso f).app ((push g).obj M.obj))
      ((asIso (pullAffineProjectionNatTrans g f _)).app M)
      (pullAffineProjection_unit_comp g f M.obj)
      (pullAffineProjection_naturality_left g f (DerivedCategory.Koszul.ι x) M.obj)
  · exact inv_comp_comp_hom (push g) ((tensorPullAffineUnitIso (g ≫ f)).app M.obj)
      ((tensorPullAffineUnitIso f).app ((push g).obj M.obj))
      ((asIso (pullAffineProjectionNatTrans g f _)).app M)
      (pullAffineProjection_unit_comp g f M.obj)
      (pullAffineProjection_naturality_left g f (DerivedCategory.Koszul.π x) M.obj)

end DCAG.DirectImageLocalization
