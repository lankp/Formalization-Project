/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/IdealPowTensorSmul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplay
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealProductTensor

/-!
# The multiplication `Iⁿ ⊗ G ⟶ Iⁿ G`

Let `X` be a scheme, `I` a quasi-coherent sheaf of ideals and `G` a module.  The multiplication
`a ⊗ g ↦ a g` is a homomorphism `Iⁿ ⊗ G ⟶ Iⁿ G`, and `Iⁿ` kills its kernel.

## Main definitions

* `smulToModule`: the homomorphism `A ⊗ G ⟶ G` of a homomorphism `A ⟶ 𝒪_X`.
* `idealPowTensorToSmul`: the homomorphism `Iⁿ ⊗ G ⟶ Iⁿ G`.

## Main results

* `smul_eq_zero_of_idealPowTensorToSmul_eq_zero`: `Iⁿ` kills the kernel.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01YB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealProduct
open DCAG.SheafOfModules.TensorUnit
open AlgebraicGeometry.SheafOfModules
  (tensorSheafUnitLeftIso tensorSheafUnitLeftIso_hom_toTensorSheafSection)

noncomputable section

universe u

/-- An element of `J N` is a finite sum of products `aⱼ gⱼ` with `aⱼ ∈ J`. -/
theorem Submodule.exists_sum_smul_of_mem_smul {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {J : Ideal R} {N : Submodule R M} {x : M} (hx : x ∈ J • N) :
    ∃ (m : ℕ) (a : Fin m → R) (g : Fin m → M), (∀ j, a j ∈ J) ∧ x = ∑ j, a j • g j := by
  refine Submodule.smul_induction_on hx
    (fun r hr y _ ↦ ⟨1, fun _ ↦ r, fun _ ↦ y, fun _ ↦ hr, by simp⟩) ?_
  rintro u v ⟨m₁, a₁, g₁, ha₁, hu⟩ ⟨m₂, a₂, g₂, ha₂, hv⟩
  refine ⟨m₁ + m₂, Fin.append a₁ a₂, Fin.append g₁ g₂, fun j ↦ ?_, ?_⟩
  · exact Fin.addCases (fun i ↦ by simpa using ha₁ i) (fun i ↦ by simpa using ha₂ i) j
  · rw [Fin.sum_univ_add]
    simp [hu, hv]

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-! ### Multiplication of sections -/

/-- The homomorphism `A ⊗ G ⟶ G`, `a ⊗ g ↦ φ(a) g`, of a homomorphism `φ : A ⟶ 𝒪_X`. -/
noncomputable def smulToModule {A : X.Modules} (φ : A ⟶ structureModule X)
    (G : X.Modules) : tensorModules A G ⟶ G :=
  ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    X.sheaf)).map (X := (A, G)) (Y := (structureModule X, G)) (φ, 𝟙 G)) ≫
    (tensorSheafUnitLeftIso X.toRingedSpace G).hom

/-- The homomorphism of `φ : A ⟶ 𝒪_X` sends the section `a ⊗ g` to `φ(a) g`. -/
theorem smulToModule_app_toTensorSheafSection {A : X.Modules}
    (φ : A ⟶ structureModule X) (G : X.Modules) (U : X.Opens) (a : Γ(A, U)) (g : Γ(G, U))
    (r : Γ(X, U)) (hr : φ.app U a = r) :
    (smulToModule φ G).app U
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace A G (op
        U)
          (a ⊗ₜ[X.presheaf.obj (op U)] g)) = r • g := by
  subst hr
  exact (congrArg (ConcreteCategory.hom
        ((tensorSheafUnitLeftIso X.toRingedSpace G).hom.val.app (op U)))
      (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap_app_toTensorSheafSection
      X.toRingedSpace A G
        (structureModule X) G φ (𝟙 G) U a g)).trans
    (tensorSheafUnitLeftIso_hom_toTensorSheafSection X.toRingedSpace G (op U) (φ.app U a) g)

/-! ### The morphism `Iⁿ ⊗_{𝒪_X} G ⟶ Iⁿ G` -/

/-- The inclusion `Iⁿ ⟶ 𝒪_X`. -/
noncomputable abbrev idealPowInclusion (I : X.IdealSheafData) (n : ℕ) :
    idealPow I n ⟶ structureModule X :=
  (idealPowerMultiple I n (structureModule X)).ι

/-- The multiplication `Iⁿ ⊗ G ⟶ G`. -/
noncomputable abbrev idealPowTensorToModule (I : X.IdealSheafData) (n : ℕ)
    (G : X.Modules) : tensorModules (idealPow I n) G ⟶ G :=
  smulToModule (idealPowInclusion I n) G

/-- The multiplication sends `∑ xⱼ ⊗ bⱼ` to `∑ sⱼ bⱼ`, where `sⱼ` is the value of `xⱼ`. -/
private theorem idealPowTensorToModule_app_sum (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    (V : X.Opens) {m : ℕ} (x : Fin m → Γ(idealPow I n, V)) (b : Fin m → Γ(G, V))
    (s : Fin m → Γ(X, V)) (hs : ∀ j, (idealPowInclusion I n).app V (x j) = s j) :
    (idealPowTensorToModule I n G).app V
      (∑ j, DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
        (idealPow I n) G (op V) (x j ⊗ₜ[X.presheaf.obj (op V)] b j)) = ∑ j, s j • b j :=
  (map_sum _ _ _).trans <| Finset.sum_congr rfl fun j _ ↦
    smulToModule_app_toTensorSheafSection _ G V (x j) (b j) (s j) (hs j)

/-- Locally the multiplication `Iⁿ ⊗ G ⟶ G` takes values in `Iⁿ G`. -/
theorem exists_mem_idealPowerMultiple_idealPowTensor (I : X.IdealSheafData) (n : ℕ)
    (G : X.Modules) (W : X.Opens) (t : Γ(tensorModules (idealPow I n) G, W)) (p : X)
    (hp : p ∈ W) :
    ∃ (V : X.Opens) (hV : V ≤ W), p ∈ V ∧
      (idealPowTensorToModule I n G).app V
          ((tensorModules (idealPow I n) G).presheaf.map (homOfLE hV).op t) ∈
        (idealPowerMultiple I n G).toSubmodule.obj (op V) := by
  obtain ⟨V, hV, hpV, m, a, b, heq⟩ :=
    exists_affineOpen_sum_toTensorSheafSection (idealPow I n) G W t p hp
  refine ⟨V.1, hV, hpV, ?_⟩
  refine Eq.subst (motive := fun z ↦ z ∈ (idealPowerMultiple I n G).toSubmodule.obj (op V.1))
    ((congrArg (ConcreteCategory.hom ((idealPowTensorToModule I n G).app V.1)) heq).trans
      (idealPowTensorToModule_app_sum I n G V.1 a b (fun j ↦ (a j).1) fun _ ↦ rfl)).symm ?_
  exact Submodule.sum_mem _ fun j _ ↦ smul_mem_idealPowerMultiple I n G _ (a j).2 (b j)

/-- The homomorphism `Iⁿ ⊗ G ⟶ Iⁿ G` given by multiplication. -/
noncomputable def idealPowTensorToSmul (I : X.IdealSheafData) (n : ℕ) (G : X.Modules) :
    tensorModules (idealPow I n) G ⟶ idealPowSmul I n G :=
  factorThruOfLocalMem (idealPowerMultiple I n G) (idealPowTensorToModule I n G)
    (exists_mem_idealPowerMultiple_idealPowTensor I n G)

/-- The values of `Iⁿ ⊗ G ⟶ Iⁿ G` as sections of `G` are those of the multiplication. -/
theorem val_idealPowTensorToSmul_app (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    (V : X.Opens) (z : Γ(tensorModules (idealPow I n) G, V)) :
    (((idealPowTensorToSmul I n G).app V z).1 : Γ(G, V)) =
      (idealPowTensorToModule I n G).app V z := rfl

/-! ### The kernel is annihilated by `Iⁿ` -/

/-- For sections `y`, `z` of `Iⁿ` with values `r`, `s` one has `r z = s y`. -/
theorem smul_comm_idealPow (I : X.IdealSheafData) (n : ℕ) {W : X.Opens}
    (y z : Γ(idealPow I n, W)) {r s : Γ(X, W)} (hr : (idealPowInclusion I n).app W y = r)
    (hs : (idealPowInclusion I n).app W z = s) :
    r • z = s • y := by
  have h : (idealPowInclusion I n).app W (r • z)
      = (idealPowInclusion I n).app W (s • y) := by
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, hr, hs]
    exact mul_comm r s
  exact Subtype.ext h

/-- For sections `a` of `A` and `b` of `G` one has `r (a ⊗ b) = (r a) ⊗ b`. -/
theorem smul_toTensorSheafSection (A G : X.Modules) (V : X.Opens) (r : Γ(X, V))
    (a : Γ(A, V)) (b : Γ(G, V)) :
    HSMul.hSMul (α := Γ(X, V)) (β := Γ(tensorModules A G, V)) r
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace A G
          (op V) (a ⊗ₜ[X.presheaf.obj (op V)] b))
      = DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace A G (op V)
          ((r • a) ⊗ₜ[X.presheaf.obj (op V)] b) :=
  (LinearMap.map_smul (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) A.val G.val)).app (op V)).hom r
      (a ⊗ₜ[X.presheaf.obj (op V)] b)).symm.trans
    (congrArg (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace A G
    (op V))
      (TensorProduct.smul_tmul' r a b))

/-- For sections `x`, `y` of `Iⁿ` with values `s`, `r` one has `r (x ⊗ b) = y ⊗ (s b)`. -/
theorem smul_toTensorSheafSection_idealPow (I : X.IdealSheafData) (n : ℕ)
    (G : X.Modules) {W : X.Opens} (y : Γ(idealPow I n, W)) {r : Γ(X, W)}
    (hr : (idealPowInclusion I n).app W y = r)
    (x : Γ(idealPow I n, W)) {s : Γ(X, W)} (hs : (idealPowInclusion I n).app W x = s)
    (b : Γ(G, W)) :
    HSMul.hSMul (α := Γ(X, W)) (β := Γ(tensorModules (idealPow I n) G, W)) r
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
          (idealPow I n) G (op W) (x ⊗ₜ[X.presheaf.obj (op W)] b))
      = DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace (idealPow
      I n) G (op W)
          (y ⊗ₜ[X.presheaf.obj (op W)] (s • b)) := by
  refine (smul_toTensorSheafSection (idealPow I n) G W r x b).trans ?_
  refine congrArg (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
  (idealPow I n) G (op W))
    ?_
  refine (congrArg (fun w : Γ(idealPow I n, W) ↦ w ⊗ₜ[X.presheaf.obj (op W)] b)
    (smul_comm_idealPow I n y x hr hs)).trans ?_
  exact (TensorProduct.smul_tmul' s y b).symm.trans (TensorProduct.smul_tmul s y b)

/-- For a section `y` of `Iⁿ` with value `r` and sections `xⱼ` with values `sⱼ` one has
`r ∑ xⱼ ⊗ bⱼ = y ⊗ ∑ sⱼ bⱼ`. -/
theorem smul_sum_toTensorSheafSection_idealPow (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    {W : X.Opens} (y : Γ(idealPow I n, W)) {r : Γ(X, W)}
    (hr : (idealPowInclusion I n).app W y = r) {m : ℕ} (x : Fin m → Γ(idealPow I n, W))
    {s : Fin m → Γ(X, W)} (hs : ∀ j, (idealPowInclusion I n).app W (x j) = s j)
    (b : Fin m → Γ(G, W)) :
    HSMul.hSMul (α := Γ(X, W)) (β := Γ(tensorModules (idealPow I n) G, W)) r
        (∑ j, DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
          (idealPow I n) G (op W) (x j ⊗ₜ[X.presheaf.obj (op W)] b j)) =
      DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
        (idealPow I n) G (op W) (y ⊗ₜ[X.presheaf.obj (op W)] ∑ j, s j • b j) := by
  refine (map_sum (((tensorModules (idealPow I n) G).smul (U := W) r).asHom.hom) _
    Finset.univ).trans ?_
  refine (Finset.sum_congr rfl fun j _ ↦
    smul_toTensorSheafSection_idealPow I n G y hr (x j) (hs j) (b j)).trans ?_
  refine (map_sum (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) (idealPow I n).val G.val)).app
        (op W)).hom _ Finset.univ).symm.trans ?_
  exact congrArg (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
    (idealPow I n) G (op W)) (TensorProduct.tmul_sum _ _ _).symm

/-- A section of `Iⁿ` kills every section of `Iⁿ ⊗ G` whose product in `G` is zero. -/
theorem smul_eq_zero_of_idealPowTensorToModule_eq_zero (I : X.IdealSheafData) (n : ℕ)
    (G : X.Modules) {V : X.Opens} {a : Γ(X, V)}
    (ha : a ∈ (idealPowerMultiple I n (structureModule X)).toSubmodule.obj (op V))
    {t : Γ(tensorModules (idealPow I n) G, V)}
    (ht : (idealPowTensorToModule I n G).app V t = 0) :
    a • t = 0 := by
  refine eq_zero_of_locally_zero _ fun p hp ↦ ?_
  obtain ⟨W, hWV, hpW, m, x, b, heq⟩ :=
    exists_affineOpen_sum_toTensorSheafSection (idealPow I n) G V t p hp
  refine ⟨W.1, hWV, hpW, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin m → Γ(X, W.1),
      ∀ j, (idealPowInclusion I n).app W.1 (x j) = s j :=
    ⟨fun j ↦ (idealPowInclusion I n).app W.1 (x j), fun _ ↦ rfl⟩
  obtain ⟨aW, haW⟩ : ∃ aW : Γ(idealPow I n, W.1),
      (idealPowInclusion I n).app W.1 aW = X.presheaf.map (homOfLE hWV).op a :=
    ⟨⟨X.presheaf.map (homOfLE hWV).op a,
      (idealPowerMultiple I n (structureModule X)).toSubmodule.map_mem (homOfLE hWV).op ha⟩,
      rfl⟩
  have h1 : (idealPowTensorToModule I n G).app W.1
      ((tensorModules (idealPow I n) G).presheaf.map (homOfLE hWV).op t) = 0 := by
    rw [← app_naturality (idealPowTensorToModule I n G) hWV t, ht, map_zero]
  have hzero : ∑ j, s j • b j = (0 : Γ(G, W.1)) := by
    refine (idealPowTensorToModule_app_sum I n G W.1 x b s hs).symm.trans ?_
    exact (congrArg (ConcreteCategory.hom ((idealPowTensorToModule I n G).app W.1))
      heq.symm).trans h1
  refine (Scheme.Modules.map_smul _ _ _ _).trans ?_
  refine (congrArg (fun u : Γ(tensorModules (idealPow I n) G, W.1) ↦
    X.presheaf.map (homOfLE hWV).op a • u) heq).trans ?_
  refine (smul_sum_toTensorSheafSection_idealPow I n G aW haW x hs b).trans ?_
  refine (congrArg (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
    (idealPow I n) G (op W.1))
    ((congrArg (fun v : Γ(G, W.1) ↦ aW ⊗ₜ[X.presheaf.obj (op W.1)] v) hzero).trans
      (TensorProduct.tmul_zero _ aW))).trans ?_
  exact map_zero _

/-- A section of `Iⁿ` kills the kernel of `Iⁿ ⊗ G ⟶ Iⁿ G`. -/
theorem smul_eq_zero_of_idealPowTensorToSmul_eq_zero (I : X.IdealSheafData) (n : ℕ)
    (G : X.Modules) {V : X.Opens} {a : Γ(X, V)}
    (ha : a ∈ (idealPowerMultiple I n (structureModule X)).toSubmodule.obj (op V))
    {t : Γ(tensorModules (idealPow I n) G, V)}
    (ht : (idealPowTensorToSmul I n G).app V t = 0) :
    a • t = 0 := by
  refine smul_eq_zero_of_idealPowTensorToModule_eq_zero I n G ha ?_
  refine (val_idealPowTensorToSmul_app I n G V t).symm.trans ?_
  exact congrArg (fun u : Γ(idealPowSmul I n G, V) ↦ (u.1 : Γ(G, V))) ht

end DCAG.AlgebraicGeometry.IdealPowerColimit

end
