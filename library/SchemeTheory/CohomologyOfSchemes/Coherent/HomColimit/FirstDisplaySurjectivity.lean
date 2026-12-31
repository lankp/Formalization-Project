/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/FirstDisplaySurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.IdealPowTensorIso
public import SchemeTheory.ConstructionsOfSchemes.Coherent.HomColimit.TensorSheafHom
public import SchemeTheory.PropertiesOfSchemes.Coherent.HomColimit.FirstDisplayInjectivity

/-!
# Extension of homomorphisms from the complement of a closed subscheme

Let `X` be a Noetherian scheme, `I` a quasi-coherent sheaf of ideals, `U` the complement of its
closed subscheme, `G` a coherent and `F` a quasi-coherent module.  Every homomorphism `G|_U ⟶ F|_U`
is the restriction of a homomorphism `Iᵏ G ⟶ F` for some `k`.

A section `θ` of the quasi-coherent sheaf `ℋom(G, F)` on `U` extends to a homomorphism
`Iⁿ ⟶ ℋom(G, F)`, that is, to `Iⁿ ⊗ G ⟶ F`.  For large `m` the submodule `Iᵐ(Iⁿ ⊗ G)` is isomorphic
to `Iⁿ⁺ᵐ G`.

## Main definitions

* `overApp`: a homomorphism `G|_U ⟶ F|_U` on the sections over an open in `U`.
* `transferHom`: the homomorphism `Iⁿ⁺ᵐ G ⟶ F` of a homomorphism `Iⁿ ⟶ ℋom(G, F)`.

## Main results

* `exists_homRestrict_eq`: the extension of `G|_U ⟶ F|_U` to `Iᵏ G ⟶ F`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01YB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealProduct
open DCAG.AlgebraicGeometry.InternalHomModules
open DCAG.AlgebraicGeometry.CoherentTFAE
open DCAG.SheafOfModules

noncomputable section

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}} {A G F : X.Modules}

/-! ### Composites and inverses on sections -/

/-- Applying a composite of morphisms of modules to a section. -/
theorem app_comp_apply {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) (V : X.Opens)
    (x : Γ(M, V)) : (f ≫ g).app V x = g.app V (f.app V x) :=
  congr($(Scheme.Modules.Hom.comp_app (U := V) f g) x)

/-- An isomorphism of modules is undone by its inverse on sections. -/
theorem app_inv_app {M N : X.Modules} (f : M ⟶ N) (hf : IsIso f) (V : X.Opens)
    (w : Γ(N, V)) : f.app V ((@inv _ _ _ _ _ hf).app V w) = w :=
  congrArg (fun q : N ⟶ N ↦ ConcreteCategory.hom (q.app V) w) (@IsIso.inv_hom_id _ _ _ _ f hf)

/-! ### Morphisms `G|_U ⟶ F|_U` on sections -/

/-- A homomorphism `G|_U ⟶ F|_U` on the sections over an open `V ⊆ U`. -/
noncomputable def overApp {U : X.Opens} (θ : G.over U ⟶ F.over U) {V : X.Opens}
    (hVU : V ≤ U) (g : Γ(G, V)) : Γ(F, V) :=
  (θ.val.app (op (Over.mk (homOfLE hVU)))).hom g

/-- A morphism `G|_U ⟶ F|_U` is linear on sections. -/
theorem overApp_smul {U : X.Opens} (θ : G.over U ⟶ F.over U) {V : X.Opens} (hVU : V ≤ U)
    (r : Γ(X, V)) (g : Γ(G, V)) : overApp θ hVU (r • g) = r • overApp θ hVU g :=
  (θ.val.app (op (Over.mk (homOfLE hVU)))).hom.map_smul r g

/-- A homomorphism `G|_U ⟶ F|_U` is compatible with finite sums of sections. -/
theorem overApp_sum {U : X.Opens} (θ : G.over U ⟶ F.over U) {V : X.Opens} (hVU : V ≤ U)
    {k : ℕ} (g : Fin k → Γ(G, V)) :
    overApp θ hVU (∑ j, g j) = ∑ j, overApp θ hVU (g j) :=
  map_sum (θ.val.app (op (Over.mk (homOfLE hVU)))).hom g Finset.univ

/-- A homomorphism `G|_U ⟶ F|_U` is compatible with restriction. -/
theorem overApp_naturality {U : X.Opens} (θ : G.over U ⟶ F.over U) {V V' : X.Opens}
    (hVU : V ≤ U) (hV'V : V' ≤ V) (g : Γ(G, V)) :
    F.presheaf.map (homOfLE hV'V).op (overApp θ hVU g)
      = overApp θ (hV'V.trans hVU) (G.presheaf.map (homOfLE hV'V).op g) :=
  (PresheafOfModules.naturality_apply θ.val
    (Over.homMk (homOfLE hV'V) (Subsingleton.elim _ _) :
      Over.mk (homOfLE (hV'V.trans hVU)) ⟶ Over.mk (homOfLE hVU)).op g).symm

/-- Two homomorphisms `G|_U ⟶ F|_U` are equal if they agree on the sections over the opens in `U`.
-/
theorem over_hom_ext {U : X.Opens} {θ θ' : G.over U ⟶ F.over U}
    (h : ∀ (V : X.Opens) (hVU : V ≤ U) (g : Γ(G, V)), overApp θ hVU g = overApp θ' hVU g) :
    θ = θ' := by
  ext W g
  exact h W.unop.left (leOfHom W.unop.hom) g

/-- The restriction to `U` of `φ : Iⁿ G ⟶ F` sends a section `g` of `G` to `φ(g)`. -/
theorem overApp_homRestrict (I : X.IdealSheafData) {n : ℕ} {U : X.Opens}
    (hU : Disjoint (U : Set X) (I.support : Set X)) (φ : idealPowSmul I n G ⟶ F)
    {V : X.Opens} (hVU : V ≤ U) (g : Γ(G, V)) :
    overApp (homRestrict I hU φ) hVU g
      = φ.app V ⟨g, mem_idealPowerMultiple_of_le I n G hU hVU g⟩ :=
  val_homRestrict_app I hU φ (op (Over.mk (homOfLE hVU))) g

/-! ### Homomorphisms into `ℋom(G, F)` away from the support of `I` -/

/-- On an open disjoint from the support of `I`, a section of `Iⁿ` with value `r` is `r` times the
section `1`. -/
theorem eq_smul_map_oneSection (I : X.IdealSheafData) (n : ℕ) {V : X.Opens}
    (hVU : V ≤ (I.support.compl : X.Opens)) (a : Γ(idealPow I n, V)) {r : Γ(X, V)}
    (hr : (a.1 : Γ(X, V)) = r) :
    a = r • (idealPow I n).presheaf.map (homOfLE hVU).op (oneSection I n) := by
  refine Subtype.ext ?_
  change (a.1 : Γ(X, V))
    = r * X.presheaf.map (homOfLE hVU).op (1 : Γ(X, (I.support.compl : X.Opens)))
  rwa [map_one, mul_one]

/-- If `ψ : Iⁿ ⟶ ℋom(G, F)` sends `1` to `θ` on `U`, then it sends a section of `Iⁿ` with value `r`
to `r θ`. -/
theorem evalSection_app_idealPow (I : X.IdealSheafData) (n : ℕ)
    {θ : G.over (I.support.compl : X.Opens) ⟶ F.over (I.support.compl : X.Opens)}
    {ψ : idealPow I n ⟶ sheafHomModules G F}
    (hψ : ψ.app (I.support.compl : X.Opens) (oneSection I n) = θ.val)
    {V : X.Opens} (hVU : V ≤ (I.support.compl : X.Opens)) (a : Γ(idealPow I n, V))
    {r : Γ(X, V)} (hr : (a.1 : Γ(X, V)) = r) (g : Γ(G, V)) :
    evalSection X.sheaf.obj G.val F.val (op V) (ψ.app V a) g = r • overApp θ hVU g := by
  have h1 : ψ.app V a
      = r • (sheafHomModules G F).presheaf.map (homOfLE hVU).op θ.val := by
    refine Eq.trans (congrArg (ConcreteCategory.hom (ψ.app V))
      (eq_smul_map_oneSection I n hVU a hr)) ?_
    refine Eq.trans (Scheme.Modules.Hom.app_smul ψ r _) ?_
    refine congrArg (fun w : Γ(sheafHomModules G F, V) ↦ r • w) ?_
    refine Eq.trans (app_naturality ψ hVU (oneSection I n)).symm ?_
    exact congrArg (ConcreteCategory.hom
      ((sheafHomModules G F).presheaf.map (homOfLE hVU).op)) hψ
  exact (congrArg (fun w : Γ(sheafHomModules G F, V) ↦
    evalSection X.sheaf.obj G.val F.val (op V) w g) h1).trans
    (evalSection_smul_left X.sheaf.obj G.val F.val (op V) r _ g)

/-- On `U` the homomorphism `Iⁿ ⊗ G ⟶ F` of `ψ` is the multiplication `Iⁿ ⊗ G ⟶ G` followed by `θ`.
-/
theorem tensorHomToModule_app_eq_overApp (I : X.IdealSheafData) (n : ℕ)
    {θ : G.over (I.support.compl : X.Opens) ⟶ F.over (I.support.compl : X.Opens)}
    {ψ : idealPow I n ⟶ sheafHomModules G F}
    (hψ : ψ.app (I.support.compl : X.Opens) (oneSection I n) = θ.val)
    {V : X.Opens} (hVU : V ≤ (I.support.compl : X.Opens))
    (t : Γ(tensorModules (idealPow I n) G, V)) :
    (tensorHomToModule ψ).app V t
      = overApp θ hVU ((idealPowTensorToModule I n G).app V t) := by
  refine sub_eq_zero.mp (eq_zero_of_locally_zero _ fun p hp ↦ ?_)
  obtain ⟨V', hV'V, hpV', k, a, b, heq⟩ :=
    exists_affineOpen_sum_toTensorSheafSection (idealPow I n) G V t p hp
  obtain ⟨r, hrdef⟩ : ∃ r : Fin k → Γ(X, V'.1), ∀ j, ((a j).1 : Γ(X, V'.1)) = r j :=
    ⟨fun j ↦ ((a j).1 : Γ(X, V'.1)), fun _ ↦ rfl⟩
  refine ⟨V'.1, hV'V, hpV', ?_⟩
  refine Eq.trans (map_sub (ConcreteCategory.hom
    (F.presheaf.map (homOfLE hV'V).op)) _ _) ?_
  refine sub_eq_zero.mpr ?_
  have hL : F.presheaf.map (homOfLE hV'V).op ((tensorHomToModule ψ).app V t)
      = ∑ j, r j • overApp θ (hV'V.trans hVU) (b j) := by
    rw [app_naturality (tensorHomToModule ψ) hV'V t, heq]
    refine (map_sum (ConcreteCategory.hom ((tensorHomToModule ψ).app V'.1)) _ Finset.univ).trans
      (Finset.sum_congr rfl fun j _ ↦
      (tensorHomToModule_app_toTensorSheafSection ψ V'.1 (a j) (b j)).trans
        (evalSection_app_idealPow I n hψ (hV'V.trans hVU) (a j) (hrdef j) (b j)))
  have hR : F.presheaf.map (homOfLE hV'V).op
        (overApp θ hVU ((idealPowTensorToModule I n G).app V t))
      = ∑ j, r j • overApp θ (hV'V.trans hVU) (b j) := by
    rw [overApp_naturality θ hVU hV'V, app_naturality (idealPowTensorToModule I n G) hV'V t, heq]
    refine (congrArg (overApp θ (hV'V.trans hVU))
      (map_sum (ConcreteCategory.hom ((idealPowTensorToModule I n G).app V'.1)) _
        Finset.univ)).trans ((overApp_sum θ (hV'V.trans hVU) _).trans <|
      Finset.sum_congr rfl fun j _ ↦
      (congrArg (overApp θ (hV'V.trans hVU))
        (smulToModule_app_toTensorSheafSection (idealPowInclusion I n) G V'.1 (a j) (b j) (r j)
          (hrdef j))).trans (overApp_smul θ (hV'V.trans hVU) (r j) (b j)))
  exact hL.trans hR.symm

/-! ### The homomorphism `Iⁿ⁺ᵐ G ⟶ F` -/

/-- The homomorphism `Iⁿ⁺ᵐ G ⟶ F` that `ψ : Iⁿ ⟶ ℋom(G, F)` defines on `Iᵐ(Iⁿ ⊗ G) ≅ Iⁿ⁺ᵐ G`. -/
noncomputable def transferHom [G.IsQuasicoherent] (I : X.IdealSheafData) {n : ℕ}
    (ψ : idealPow I n ⟶ sheafHomModules G F) (m : ℕ)
    (hiso : IsIso (idealPowSmulTensorToSmul I n m G)) :
    idealPowSmul I (n + m) G ⟶ F :=
  @inv _ _ _ _ _ hiso ≫
    submoduleι (idealPowerMultiple I m (tensorModules (idealPow I n) G)) ≫
      tensorHomToModule ψ

/-- If `ψ` sends `1` to `θ` on `U`, then the homomorphism `Iⁿ⁺ᵐ G ⟶ F` of `ψ` restricts to `θ`. -/
theorem homRestrict_transferHom [G.IsQuasicoherent] (I : X.IdealSheafData) {n : ℕ}
    {θ : G.over (I.support.compl : X.Opens) ⟶ F.over (I.support.compl : X.Opens)}
    {ψ : idealPow I n ⟶ sheafHomModules G F}
    (hψ : ψ.app (I.support.compl : X.Opens) (oneSection I n) = θ.val) (m : ℕ)
    (hiso : IsIso (idealPowSmulTensorToSmul I n m G)) :
    homRestrict I (disjoint_supportCompl_support I) (transferHom I ψ m hiso) = θ := by
  refine over_hom_ext fun V hVU g ↦ ?_
  refine Eq.trans (overApp_homRestrict I (disjoint_supportCompl_support I)
    (transferHom I ψ m hiso) hVU g) ?_
  refine Eq.trans (app_comp_apply (@inv _ _ _ _ _ hiso) _ V _) ?_
  refine Eq.trans (app_comp_apply (submoduleι
    (idealPowerMultiple I m (tensorModules (idealPow I n) G))) (tensorHomToModule ψ) V _) ?_
  refine Eq.trans (tensorHomToModule_app_eq_overApp I n hψ hVU _) ?_
  refine congrArg (overApp θ hVU) ?_
  refine Eq.trans (app_comp_apply (submoduleι
    (idealPowerMultiple I m (tensorModules (idealPow I n) G)))
      (idealPowTensorToModule I n G) V _).symm ?_
  refine Eq.trans (val_idealPowSmulTensorToSmul_app I n m G V _).symm ?_
  exact congrArg (fun y : Γ(idealPowSmul I (n + m) G, V) ↦ (y.1 : Γ(G, V)))
    (app_inv_app (idealPowSmulTensorToSmul I n m G) hiso V _)

/-! ### The extension -/

/-- Let `G` be a coherent and `F` a quasi-coherent module on a Noetherian scheme.  Every
homomorphism `G|_U ⟶ F|_U` on the complement of the support of `I` is the restriction of a
homomorphism `Iᵏ G ⟶ F` for some `k`. -/
theorem exists_homRestrict_eq [AlgebraicGeometry.IsNoetherian X] (I : X.IdealSheafData)
    (G F : X.Modules) [G.IsCoherent] [F.IsQuasicoherent]
    (θ : G.over (I.support.compl : X.Opens) ⟶ F.over (I.support.compl : X.Opens)) :
    ∃ (k : ℕ) (φ : idealPowSmul I k G ⟶ F),
      homRestrict I (disjoint_supportCompl_support I) φ = θ := by
  have hGqc : G.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isCoherent G
  have := isQuasicoherent_sheafHomModules G F (isFinitePresentation_of_isCoherent' G)
  obtain ⟨n, ψ, hψ⟩ := exists_hom_idealPow_app_oneSection_eq_of_isQuasicoherent I
    (sheafHomModules G F) θ.val
  obtain ⟨c, hc⟩ := exists_isIso_idealPowSmulTensorToSmul I n G ‹G.IsCoherent›
  exact ⟨n + c, transferHom I ψ c (hc c le_rfl), homRestrict_transferHom I hψ c (hc c le_rfl)⟩

end DCAG.AlgebraicGeometry.IdealPowerColimit

end
