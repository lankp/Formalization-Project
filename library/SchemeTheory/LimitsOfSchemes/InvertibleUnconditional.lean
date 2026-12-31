/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/InvertibleUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue

/-!
# Descent of invertible modules through a limit of schemes

Let `S = lim Sᵢ` be the limit of a cofiltered system of quasi-compact quasi-separated schemes with
affine transition morphisms. Every invertible module on `S` is the pullback of one on some `Sᵢ`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_isIso_pullback_of_isLimit`: a morphism of finitely
  presented modules that becomes an isomorphism on the limit does so at a stage.
* `DCAG.AlgebraicGeometry.ModuleLimits.exists_iso_pullback_of_isLimit`: finitely presented modules
  isomorphic on the limit are so at a stage.
* `DCAG.AlgebraicGeometry.ModuleLimits.exists_isInvertible_pullback_iso_of_isLimit`: the statement
  on invertible modules.

## References

* [Stacks Project, Tag 0B8W](https://stacks.math.columbia.edu/tag/0B8W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DCAG.SheafOfModules (IsInvertible)

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

open Scheme.Modules

/-- Morphisms that correspond, under monomorphisms `a` and `b`, to morphisms with composite the
identity have composite the identity. -/
private theorem comp_eq_id_of_comp_eq {C : Type*} [Category C] {A B A' B' : C} (a : A' ⟶ A) [Mono a]
    (b : B' ⟶ B) {q : A ⟶ B} {r : B ⟶ A} (hqr : q ≫ r = 𝟙 A) {p : A' ⟶ B'} {t : B' ⟶ A'}
    (hp : p ≫ b = a ≫ q) (ht : t ≫ a = b ≫ r) : p ≫ t = 𝟙 A' := by
  rw [← cancel_mono a, Category.assoc, ht, reassoc_of% hp, hqr, Category.comp_id, Category.id_comp]

variable {I : Type u} [Category.{v} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)

include c in
/-- Two pairs of morphisms of modules of finite presentation on a stage with equal pullbacks to the
limit have equal pullbacks to one later stage. -/
private theorem exists_pullback_map_eq_and_eq (hc : IsLimit c) (m : I) [CompactSpace (D.obj m)]
    {A B A' B' : (D.obj m).Modules} [A.IsFinitePresentation]
    [B.IsFinitePresentation] [A'.IsFinitePresentation] [B'.IsFinitePresentation]
    {f g : A ⟶ B} {f' g' : A' ⟶ B'}
    (h : (Scheme.Modules.pullback (c.π.app m)).map f = (Scheme.Modules.pullback (c.π.app m)).map g)
    (h' : (Scheme.Modules.pullback (c.π.app m)).map f' =
      (Scheme.Modules.pullback (c.π.app m)).map g') :
    ∃ (k : I) (e : k ⟶ m), (Scheme.Modules.pullback (D.map e)).map f =
        (Scheme.Modules.pullback (D.map e)).map g ∧
      (Scheme.Modules.pullback (D.map e)).map f' = (Scheme.Modules.pullback (D.map e)).map g' := by
  obtain ⟨n₁, g₁, h₁⟩ := exists_pullback_map_eq_of_isLimit' D c hc m _ _ _ _ h
  obtain ⟨n₂, g₂, h₂⟩ := exists_pullback_map_eq_of_isLimit' D c hc m _ _ _ _ h'
  obtain ⟨k, a, b, hab⟩ := IsCofiltered.cospan g₁ g₂
  have h₁' := pullback_map_eq_of_precomp (D.map a) (D.map g₁) h₁
  have h₂' := pullback_map_eq_of_precomp (D.map b) (D.map g₂) h₂
  rw [← D.map_comp] at h₁' h₂'
  rw [← hab] at h₂'
  exact ⟨k, a ≫ g₁, h₁', h₂'⟩

include c in
/-- A morphism of modules of finite presentation on a stage `D.obj j` whose pullback to the limit is
an isomorphism has invertible pullback along some transition morphism `g : k ⟶ j`. -/
theorem exists_isIso_pullback_of_isLimit (hc : IsLimit c) [∀ i : I, CompactSpace (D.obj i)]
    [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (j : I) (A B : (D.obj j).Modules) (_ : A.IsFinitePresentation)
    (_ : B.IsFinitePresentation) (ψ : A ⟶ B)
    (_ : IsIso ((Scheme.Modules.pullback (c.π.app j)).map ψ)) :
    ∃ (k : I) (g : k ⟶ j), IsIso ((Scheme.Modules.pullback (D.map g)).map ψ) := by
  let f : c.pt ⟶ D.obj j := c.π.app j
  obtain ⟨m, e, θ, hθ⟩ := exists_map_of_pullback_canonical_of_isLimit' D c hc j B A
    (inv ((Scheme.Modules.pullback f).map ψ))
  let F := Scheme.Modules.pullback (D.map e)
  let P := Scheme.Modules.pullback (c.π.app m)
  have : (F.obj A).IsFinitePresentation := isFinitePresentation_pullback (D.map e) A
  have : (F.obj B).IsFinitePresentation := isFinitePresentation_pullback (D.map e) B
  let a (K : (D.obj j).Modules) := canHom (c.π.app m) (D.map e) f (c.w e) K
  have hnat : P.map (F.map ψ) ≫ a B = a A ≫ (Scheme.Modules.pullback f).map ψ :=
    (canNatIso (c.π.app m) (D.map e) f (c.w e)).hom.naturality ψ
  have e₁ : P.map (F.map ψ ≫ θ) = P.map (𝟙 (F.obj A)) := by
    rw [P.map_comp, P.map_id]
    exact comp_eq_id_of_comp_eq (a A) (a B) (IsIso.hom_inv_id _) hnat hθ
  have e₂ : P.map (θ ≫ F.map ψ) = P.map (𝟙 (F.obj B)) := by
    rw [P.map_comp, P.map_id]
    exact comp_eq_id_of_comp_eq (a B) (a A) (IsIso.inv_hom_id _) hθ hnat
  obtain ⟨k, g, h₁, h₂⟩ := exists_pullback_map_eq_and_eq D c hc m e₁ e₂
  have hfin : IsIso ((F ⋙ Scheme.Modules.pullback (D.map g)).map ψ) :=
    ⟨(Scheme.Modules.pullback (D.map g)).map θ, (Functor.map_comp _ _ _).symm.trans
      (h₁.trans (CategoryTheory.Functor.map_id _ _)),
      (Functor.map_comp _ _ _).symm.trans (h₂.trans (CategoryTheory.Functor.map_id _ _))⟩
  exact ⟨k, g ≫ e, (NatIso.isIso_map_iff
    (canNatIso (D.map g) (D.map e) (D.map (g ≫ e)) (D.map_comp g e).symm) ψ).mp hfin⟩

include c in
/-- Two modules of finite presentation on a stage whose pullbacks to the limit are isomorphic have
isomorphic pullbacks to some later stage. -/
theorem exists_iso_pullback_of_isLimit (hc : IsLimit c) [∀ i : I, CompactSpace (D.obj i)]
    [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (i : I) (A B : (D.obj i).Modules) (hA : A.IsFinitePresentation)
    (hB : B.IsFinitePresentation)
    (h : Nonempty ((Scheme.Modules.pullback (c.π.app i)).obj A ≅
      (Scheme.Modules.pullback (c.π.app i)).obj B)) :
    ∃ (j : I) (e : j ⟶ i), Nonempty ((Scheme.Modules.pullback (D.map e)).obj A ≅
      (Scheme.Modules.pullback (D.map e)).obj B) := by
  obtain ⟨φ⟩ := h
  obtain ⟨j, e, φj, heq⟩ := exists_map_of_pullback_canonical_of_isLimit' D c hc i A B φ.hom
  have : IsIso ((Scheme.Modules.pullback (c.π.app j)).map φj ≫
      canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) B) := by
    rw [heq]
    infer_instance
  obtain ⟨k, g, hg⟩ := exists_isIso_pullback_of_isLimit D c hc j _ _
    (isFinitePresentation_pullback (D.map e) A) (isFinitePresentation_pullback (D.map e) B) φj
    (IsIso.of_isIso_comp_right _ (canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) B))
  exact ⟨k, g ≫ e, ⟨(canIso (D.map g) (D.map e) _ (D.map_comp g e).symm A).symm ≪≫
    @asIso _ _ _ _ _ hg ≪≫ canIso (D.map g) (D.map e) _ (D.map_comp g e).symm B⟩⟩

/-- If `L` and `N` are the pullbacks of `L'` and `N'` and `L ⊗ N` is trivial, the pullback of
`L' ⊗ N'` is that of the structure sheaf. -/
private noncomputable def pullbackTensorIsoPullbackUnit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L' N' : Y.Modules) {L N : X.Modules} (eL : L ≅ (Scheme.Modules.pullback f).obj L')
    (eN : N ≅ (Scheme.Modules.pullback f).obj N')
    (e : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨X.sheaf.obj,
      Presheaf.isSheaf_of_isSheaf_comp _ X.sheaf.obj (forget₂ CommRingCat RingCat)
        X.ringCatSheaf.property⟩).obj L).obj N ≅ _root_.SheafOfModules.unit X.ringCatSheaf) :
    (Scheme.Modules.pullback f).obj (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.sheaf.obj,
      Presheaf.isSheaf_of_isSheaf_comp _ Y.sheaf.obj (forget₂ CommRingCat RingCat)
        Y.ringCatSheaf.property⟩).obj L').obj N') ≅
      (Scheme.Modules.pullback f).obj (_root_.SheafOfModules.unit Y.ringCatSheaf) :=
  pullbackTensorIso f L' N' ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨X.sheaf.obj,
      Presheaf.isSheaf_of_isSheaf_comp _ X.sheaf.obj (forget₂ CommRingCat RingCat)
        X.ringCatSheaf.property⟩).mapIso eL.symm).app ((Scheme.Modules.pullback f).obj N') ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨X.sheaf.obj,
      Presheaf.isSheaf_of_isSheaf_comp _ X.sheaf.obj (forget₂ CommRingCat RingCat)
        X.ringCatSheaf.property⟩).obj L).mapIso eN.symm ≪≫
    e ≪≫ (Scheme.Modules.pullbackUnitIso f).symm

include c in
/-- Let `S = lim Sᵢ` be the limit of a cofiltered system of quasi-compact quasi-separated schemes
with affine transition morphisms. Every invertible `𝒪_S`-module is the pullback of an invertible
`𝒪_{Sᵢ}`-module for some `i`. -/
@[stacks 0B8W "(2)"]
theorem exists_isInvertible_pullback_iso_of_isLimit
    [∀ i : I, CompactSpace (D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c)
    (L : c.pt.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible c.pt.sheaf.obj c.pt.ringCatSheaf.property L) :
    ∃ (i : I) (Lᵢ : (D.obj i).Modules),
      DCAG.SheafOfModules.IsInvertible (D.obj i).sheaf.obj (D.obj i).ringCatSheaf.property Lᵢ ∧
        Nonempty (L ≅ (Scheme.Modules.pullback (c.π.app i)).obj Lᵢ) := by
  obtain ⟨(N : c.pt.Modules), ⟨e⟩⟩ :=
    (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
      (O := c.pt.sheaf.obj) (hO := c.pt.ringCatSheaf.property) L).mp hL
  have : L.IsFinitePresentation :=
    @AlgebraicGeometry.SheafOfModules.isFinitePresentation_of_isInvertible c.pt L hL
  have : N.IsFinitePresentation :=
    @AlgebraicGeometry.SheafOfModules.isFinitePresentation_of_isInvertible c.pt N
      (DCAG.SheafOfModules.Invertible.isInvertible_of_tensor_iso_unit_right _ _ e)
  obtain ⟨i, L₀, hL₀, ⟨eL⟩⟩ := exists_isFinitePresentation_pullback_iso_of_qcqs D c hc L
  obtain ⟨i', N₀, hN₀, ⟨eN⟩⟩ := exists_isFinitePresentation_pullback_iso_of_qcqs D c hc N
  obtain ⟨k, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs i i'
  let L₁ := (Scheme.Modules.pullback (D.map a)).obj L₀
  let N₁ := (Scheme.Modules.pullback (D.map b)).obj N₀
  let eL₁ : L ≅ (Scheme.Modules.pullback (c.π.app k)).obj L₁ :=
    eL ≪≫ (canIso (c.π.app k) (D.map a) _ (c.w a) L₀).symm
  let eN₁ : N ≅ (Scheme.Modules.pullback (c.π.app k)).obj N₁ :=
    eN ≪≫ (canIso (c.π.app k) (D.map b) _ (c.w b) N₀).symm
  obtain ⟨m, q, ⟨ψ⟩⟩ := exists_iso_pullback_of_isLimit D c hc k _ _
    (isFinitePresentation_tensorSheaf (D.obj k) L₁ N₁ (isFinitePresentation_pullback (D.map a) L₀)
      (isFinitePresentation_pullback (D.map b) N₀)) (isFinitePresentation_unit (D.obj k))
    ⟨pullbackTensorIsoPullbackUnit (c.π.app k) L₁ N₁ eL₁ eN₁ e⟩
  exact ⟨m, (Scheme.Modules.pullback (D.map q)).obj L₁,
    DCAG.SheafOfModules.isInvertible_of_tensor_iso_unit _ _
      ((pullbackTensorIso (D.map q) L₁ N₁).symm ≪≫ ψ ≪≫
        Scheme.Modules.pullbackUnitIso (D.map q)),
    ⟨eL₁ ≪≫ (canIso (c.π.app m) (D.map q) _ (c.w q) L₁).symm⟩⟩

end DCAG.AlgebraicGeometry.ModuleLimits
