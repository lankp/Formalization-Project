/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/MorphismDescentGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.MorphismDescentAgree
public import SchemeTheory.TopologiesOnSchemes.PullbackCoverGlueing

/-!
# Descent of finitely presented modules and their morphisms through a cofiltered limit

Let `D` be a cofiltered diagram of quasi-compact quasi-separated schemes with affine transition
morphisms. Modules of finite presentation on the limit, and morphisms between pullbacks of such
modules, come from a stage: parts (1) and (2) of [Stacks, Tag 01ZR].

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.canMerge` and `DCAG.AlgebraicGeometry.ModuleLimits.canSplit`:
  morphisms between iterated pullbacks and between pullbacks along the composite.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_map_of_pullback_of_isLimit`: descent of morphisms.
* `DCAG.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_qcqs`: descent of
  modules.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-! ### Morphisms of iterated pullbacks and of pullbacks along a composite -/

section Conjugation

variable {Zk Zj Zi : Scheme.{u}} (m : Zk ⟶ Zj) (g : Zj ⟶ Zi) (mg : Zk ⟶ Zi)
  (hmg : m ≫ g = mg) {F G : Zi.Modules}

/-- A morphism between the pullbacks along `m` of the pullbacks along `g` of `F` and `G`, as a
morphism between the pullbacks along the composite `mg`. -/
noncomputable def canMerge
    (θ : (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj F) ⟶
      (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj G)) :
    (Scheme.Modules.pullback mg).obj F ⟶ (Scheme.Modules.pullback mg).obj G :=
  (canIso m g mg hmg F).inv ≫ θ ≫ canHom m g mg hmg G

/-- A morphism between the pullbacks along a composite `mg`, as a morphism between the iterated
pullbacks. -/
noncomputable def canSplit
    (Φ : (Scheme.Modules.pullback mg).obj F ⟶ (Scheme.Modules.pullback mg).obj G) :
    (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj F) ⟶
      (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj G) :=
  canHom m g mg hmg F ≫ Φ ≫ (canIso m g mg hmg G).inv

/-- The canonical isomorphism carries `canSplit` of a morphism to that morphism. -/
theorem canHom_comp_canSplit
    (Φ : (Scheme.Modules.pullback mg).obj F ⟶ (Scheme.Modules.pullback mg).obj G) :
    canSplit m g mg hmg Φ ≫ canHom m g mg hmg G = canHom m g mg hmg F ≫ Φ := by
  simp only [canSplit, Category.assoc, ← canIso_hom, Iso.inv_hom_id, Category.comp_id]

/-- `canMerge` is a left inverse of `canSplit`. -/
theorem canMerge_canSplit
    (Φ : (Scheme.Modules.pullback mg).obj F ⟶ (Scheme.Modules.pullback mg).obj G) :
    canMerge m g mg hmg (canSplit m g mg hmg Φ) = Φ := by
  rw [canMerge, canHom_comp_canSplit, ← canIso_hom m g mg hmg F, Iso.inv_hom_id_assoc]

/-- `canMerge` of `θ` is `Φ` if and only if the canonical isomorphism carries `θ` to `Φ`. -/
theorem canMerge_eq_iff
    (θ : (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj F) ⟶
      (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj G))
    (Φ : (Scheme.Modules.pullback mg).obj F ⟶ (Scheme.Modules.pullback mg).obj G) :
    canMerge m g mg hmg θ = Φ ↔
      θ ≫ canHom m g mg hmg G = canHom m g mg hmg F ≫ Φ := by
  rw [canMerge, Iso.inv_comp_eq, canIso_hom]

/-- `canSplit` is a left inverse of `canMerge`. -/
theorem canSplit_canMerge
    (θ : (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj F) ⟶
      (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj G)) :
    canSplit m g mg hmg (canMerge m g mg hmg θ) = θ := by
  rw [← cancel_mono (canHom m g mg hmg G), canHom_comp_canSplit]
  exact ((canMerge_eq_iff m g mg hmg θ _).mp rfl).symm

/-- A morphism whose `canMerge` is `Φ` is `canSplit` of `Φ`. -/
theorem eq_canSplit_of_canMerge_eq
    (θ : (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj F) ⟶
      (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback g).obj G))
    (Φ : (Scheme.Modules.pullback mg).obj F ⟶ (Scheme.Modules.pullback mg).obj G)
    (h : canMerge m g mg hmg θ = Φ) : θ = canSplit m g mg hmg Φ := by
  rw [← h, canSplit_canMerge]

/-- `DCAG.AlgebraicGeometry.ModuleLimits.canStep` is `DCAG.AlgebraicGeometry.ModuleLimits.canMerge`
of the pullback of the morphism. -/
theorem canStep_eq_canMerge
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G) :
    canStep m g mg hmg ψ = canMerge m g mg hmg ((Scheme.Modules.pullback m).map ψ) := rfl

/-- `canStep` of `ψ` is `Φ` if and only if the canonical isomorphism carries the pullback of `ψ`
along `m` to `Φ`. -/
theorem canStep_eq_iff
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G)
    (Φ : (Scheme.Modules.pullback mg).obj F ⟶ (Scheme.Modules.pullback mg).obj G) :
    canStep m g mg hmg ψ = Φ ↔
      (Scheme.Modules.pullback m).map ψ ≫ canHom m g mg hmg G = canHom m g mg hmg F ≫ Φ := by
  rw [canStep_eq_canMerge, canMerge_eq_iff]

/-- Two morphisms with the same `DCAG.AlgebraicGeometry.ModuleLimits.canStep` have the same
pullback. -/
theorem pullback_map_eq_of_canStep_eq
    {ψ ψ' : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G}
    (h : canStep m g mg hmg ψ = canStep m g mg hmg ψ') :
    (Scheme.Modules.pullback m).map ψ = (Scheme.Modules.pullback m).map ψ' := by
  have key := congrArg (canSplit m g mg hmg) h
  rwa [canStep_eq_canMerge, canStep_eq_canMerge, canSplit_canMerge, canSplit_canMerge] at key

end Conjugation

/-! ### Chains of three morphisms -/

section Chain

variable {A C B X : Scheme.{u}} (t : A ⟶ C) (s : C ⟶ B) (g : B ⟶ X) (m : A ⟶ B) (p : C ⟶ X)
  (q : A ⟶ X) (hts : t ≫ s = m) (hsg : s ≫ g = p) (hmg : m ≫ g = q) (htp : t ≫ p = q)
  {F G : X.Modules}

/-- For morphisms `A ⟶ C ⟶ B ⟶ X`, if a morphism between the pullbacks to `C` has `canStep` equal to
`canSplit` of `Φ`, then its `canMerge` has `canStep` equal to `Φ`. -/
theorem canStep_canMerge_of_canStep_eq_canSplit
    (Φ : (Scheme.Modules.pullback q).obj F ⟶ (Scheme.Modules.pullback q).obj G)
    (θ : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback g).obj F) ⟶
      (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback g).obj G))
    (h : canStep t s m hts θ = canSplit m g q hmg Φ) :
    canStep t p q htp (canMerge s g p hsg θ) = Φ := by
  rw [canStep_eq_iff] at h ⊢
  have cocF := canHom_comp t s g m p q hts hsg hmg htp F
  have cocG := canHom_comp t s g m p q hts hsg hmg htp G
  simp only [canMerge, Functor.map_comp, Category.assoc]
  rw [cocG, reassoc_of% h, canHom_comp_canSplit, ← reassoc_of% cocF,
    ← canIso_hom s g p hsg F, Iso.inv_hom_id_map_assoc]

end Chain

/-! ### Splitting and further pullback -/

section Further

variable {A C B X : Scheme.{u}} (v : A ⟶ C) (u : C ⟶ B) (g : B ⟶ X) (vu : A ⟶ B) (ug : C ⟶ X)
  (vug : A ⟶ X) (hvu : v ≫ u = vu) (hug : u ≫ g = ug) (hvug : v ≫ ug = vug)
  (hvu' : vu ≫ g = vug) {F G : X.Modules}

/-- `canSplit` commutes with `canStep`. -/
theorem canSplit_canStep
    (Φ : (Scheme.Modules.pullback ug).obj F ⟶ (Scheme.Modules.pullback ug).obj G) :
    canStep v u vu hvu (canSplit u g ug hug Φ)
      = canSplit vu g vug hvu' (canStep v ug vug hvug Φ) := by
  refine eq_canSplit_of_canMerge_eq vu g vug hvu' _ _ ?_
  rw [canMerge_eq_iff]
  have cocF := canHom_comp v u g vu ug vug hvu hug hvu' hvug F
  have cocG := canHom_comp v u g vu ug vug hvu hug hvu' hvug G
  simp only [canStep, Category.assoc, canIso_hom]
  rw [← cocG, ← Functor.map_comp_assoc, canHom_comp_canSplit, Functor.map_comp, Category.assoc,
    ← canHom_comp_canStep v ug vug hvug Φ, reassoc_of% cocF, ← canIso_hom v u vu hvu,
    Iso.inv_hom_id_assoc, ← canIso_hom v ug vug hvug F, Iso.inv_hom_id_assoc]

end Further

/-! ### Descent over an affine open of a stage -/

section Local

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)

/-- Over the preimage of an affine open `W` of the stage `D.obj i`, a morphism of the pullbacks of
`F` and `G` to the limit comes from a morphism at some stage over `i`. -/
private theorem exists_over_canStep_eq_canSplit (hc : IsLimit c) (i : I)
    {W : (D.obj i).Opens} (hW : IsAffineOpen W)
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (Φ : (Scheme.Modules.pullback (preimageHom (c.π.app i) W)).obj F ⟶
      (Scheme.Modules.pullback (preimageHom (c.π.app i) W)).obj G) :
    ∃ (k : Over i) (e : k ⟶ Over.mk (𝟙 i))
      (hts : coneRes D c k.hom W ≫ (EventualLimit.preimageDiagram D i W).map e
        = coneRes D c (𝟙 i) W)
      (φk : (Scheme.Modules.pullback ((EventualLimit.preimageDiagram D i W).map e)).obj
            ((Scheme.Modules.pullback (preimageHom (D.map (𝟙 i)) W)).obj F) ⟶
          (Scheme.Modules.pullback ((EventualLimit.preimageDiagram D i W).map e)).obj
            ((Scheme.Modules.pullback (preimageHom (D.map (𝟙 i)) W)).obj G)),
      canStep (coneRes D c k.hom W) ((EventualLimit.preimageDiagram D i W).map e)
          (coneRes D c (𝟙 i) W) hts φk
        = canSplit (coneRes D c (𝟙 i) W) (preimageHom (D.map (𝟙 i)) W)
            (preimageHom (c.π.app i) W) (coneRes_comp_preimageHom D c (𝟙 i) W) Φ := by
  have haff : ∀ k : Over i, IsAffine ((EventualLimit.preimageDiagram D i W).obj k) :=
    EventualLimit.isAffine_preimageDiagram_obj D i hW
  have hdl : IsLimit (EventualLimit.preimageCone D c i W) :=
    EventualLimit.isLimitPreimageCone D c hc i W
  have hFfp : ((Scheme.Modules.pullback (preimageHom (D.map (𝟙 i)) W)).obj
      F).IsFinitePresentation := isFinitePresentation_pullback _ F
  have hGfp : ((Scheme.Modules.pullback (preimageHom (D.map (𝟙 i)) W)).obj
      G).IsFinitePresentation := isFinitePresentation_pullback _ G
  obtain ⟨k, e, φk, hφk⟩ := @exists_map_of_pullback_canonical_of_isAffine' _ _ _
    (EventualLimit.preimageDiagram D i W) (EventualLimit.preimageCone D c i W) haff hdl
    (Over.mk (𝟙 i)) _ _ hFfp hGfp
    (canSplit (coneRes D c (𝟙 i) W) (preimageHom (D.map (𝟙 i)) W) (preimageHom (c.π.app i) W)
      (coneRes_comp_preimageHom D c (𝟙 i) W) Φ)
  exact ⟨k, e, (EventualLimit.preimageCone D c i W).w e, φk,
    (canStep_eq_iff ((EventualLimit.preimageCone D c i W).π.app k)
      ((EventualLimit.preimageDiagram D i W).map e)
      ((EventualLimit.preimageCone D c i W).π.app (Over.mk (𝟙 i)))
      ((EventualLimit.preimageCone D c i W).w e) φk _).mpr hφk⟩

/-- A morphism of the pullbacks to the limit of two modules of finite presentation on the stage
`D.obj i` descends over every affine open of `D.obj i` to a stage over `i`. -/
theorem exists_isStageDescent_of_isAffineOpen (hc : IsLimit c) (i : I)
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (φ : (Scheme.Modules.pullback (c.π.app i)).obj F ⟶
      (Scheme.Modules.pullback (c.π.app i)).obj G)
    {W : (D.obj i).Opens} (hW : IsAffineOpen W) :
    ∃ (j : I) (e : j ⟶ i)
      (ψ : (Scheme.Modules.pullback (preimageHom (D.map e) W)).obj F ⟶
        (Scheme.Modules.pullback (preimageHom (D.map e) W)).obj G),
      IsStageDescent D c e φ W ψ := by
  obtain ⟨k, e, hts, φk, hφk⟩ :=
    exists_over_canStep_eq_canSplit D c hc i hW F G (limitRestrictHom D c φ W)
  have hw : e.left ≫ 𝟙 i = k.hom := Over.w e
  have hgf : D.map e.left ≫ D.map (𝟙 i) = D.map k.hom := by rw [← D.map_comp, hw]
  have hsg : (EventualLimit.preimageDiagram D i W).map e ≫ preimageHom (D.map (𝟙 i)) W
      = preimageHom (D.map k.hom) W :=
    preimageRes_comp_preimageHom (D.map e.left) (D.map (𝟙 i)) (D.map k.hom) hgf W
  refine ⟨k.left, k.hom, canMerge ((EventualLimit.preimageDiagram D i W).map e)
    (preimageHom (D.map (𝟙 i)) W) (preimageHom (D.map k.hom) W) hsg φk, ?_⟩
  refine (canStep_eq_iff (coneRes D c k.hom W) (preimageHom (D.map k.hom) W)
    (preimageHom (c.π.app i) W) (coneRes_comp_preimageHom D c k.hom W) _ _).mp ?_
  exact canStep_canMerge_of_canStep_eq_canSplit (coneRes D c k.hom W)
    ((EventualLimit.preimageDiagram D i W).map e) (preimageHom (D.map (𝟙 i)) W)
    (coneRes D c (𝟙 i) W) (preimageHom (D.map k.hom) W) (preimageHom (c.π.app i) W) hts hsg
    (coneRes_comp_preimageHom D c (𝟙 i) W) (coneRes_comp_preimageHom D c k.hom W)
    (limitRestrictHom D c φ W) φk hφk

end Local

/-! ### Descent for a quasi-compact quasi-separated stage -/

section Glue

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)

omit [IsCofiltered I] [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] in
/-- Morphisms over the members of an open cover of a stage that agree on the intersections come from
one morphism. -/
private theorem exists_pullback_map_eq_canSplit {i k : I} (e : k ⟶ i) (F G : (D.obj i).Modules)
    {ι : Type u} (V : ι → (D.obj i).Opens) (hV : ∀ x, ∃ a, x ∈ V a)
    (ψ : ∀ a, (Scheme.Modules.pullback (preimageHom (D.map e) (V a))).obj F ⟶
      (Scheme.Modules.pullback (preimageHom (D.map e) (V a))).obj G)
    (hψ : ∀ a b, preimageHomLE (D.map e) (inf_le_left : V a ⊓ V b ≤ V a) (ψ a) =
      preimageHomLE (D.map e) inf_le_right (ψ b)) :
    ∃ φ : (Scheme.Modules.pullback (D.map e)).obj F ⟶ (Scheme.Modules.pullback (D.map e)).obj G,
      ∀ a, (Scheme.Modules.pullback (D.map e ⁻¹ᵁ V a).ι).map φ =
        canSplit (D.map e ⁻¹ᵁ V a).ι (D.map e) (preimageHom (D.map e) (V a)) rfl (ψ a) := by
  have hsplit (a b x : ι) (h : V a ⊓ V b ≤ V x) :
      canStep ((D.obj k).homOfLE ((D.map e).preimage_mono h)) (D.map e ⁻¹ᵁ V x).ι
          (D.map e ⁻¹ᵁ (V a ⊓ V b)).ι ((D.obj k).homOfLE_ι _)
          (canSplit (D.map e ⁻¹ᵁ V x).ι (D.map e) (preimageHom (D.map e) (V x)) rfl (ψ x))
        = canSplit (D.map e ⁻¹ᵁ (V a ⊓ V b)).ι (D.map e) (preimageHom (D.map e) (V a ⊓ V b)) rfl
          (preimageHomLE (D.map e) h (ψ x)) :=
    canSplit_canStep ((D.obj k).homOfLE ((D.map e).preimage_mono h)) (D.map e ⁻¹ᵁ V x).ι (D.map e)
      (D.map e ⁻¹ᵁ (V a ⊓ V b)).ι (preimageHom (D.map e) (V x))
      (preimageHom (D.map e) (V a ⊓ V b)) ((D.obj k).homOfLE_ι _) rfl
      (preimageLE_comp_preimageHom (D.map e) h) rfl _
  have hZ (a b : ι) : (D.map e ⁻¹ᵁ V a) ⊓ (D.map e ⁻¹ᵁ V b) ≤ D.map e ⁻¹ᵁ (V a ⊓ V b) :=
    fun _ hx ↦ hx
  have hcov (x : D.obj k) : ∃ a, x ∈ D.map e ⁻¹ᵁ V a := hV ((D.map e).base x)
  exact exists_pullback_map_eq_of_cover (fun a ↦ D.map e ⁻¹ᵁ V a) hcov
    (fun a b ↦ D.map e ⁻¹ᵁ (V a ⊓ V b))
    (fun _ _ ↦ (D.map e).preimage_mono inf_le_left)
    (fun _ _ ↦ (D.map e).preimage_mono inf_le_right) hZ
    (fun a ↦ canSplit (D.map e ⁻¹ᵁ V a).ι (D.map e) (preimageHom (D.map e) (V a)) rfl (ψ a))
    fun a b ↦ (hsplit a b a inf_le_left).trans
      ((congrArg _ (hψ a b)).trans (hsplit a b b inf_le_right).symm)

omit [IsCofiltered I] [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] in
/-- If the restriction of a morphism at a stage to the preimage of an open `V` descends the
restriction of `φ`, the morphism itself descends `φ` over the preimage of `V` in the limit. -/
private theorem pullback_map_canStep_eq_of_isStageDescent {i k : I} (e : k ⟶ i)
    {F G : (D.obj i).Modules} (φ : (Scheme.Modules.pullback (c.π.app i)).obj F ⟶
      (Scheme.Modules.pullback (c.π.app i)).obj G)
    (φk : (Scheme.Modules.pullback (D.map e)).obj F ⟶ (Scheme.Modules.pullback (D.map e)).obj G)
    (V : (D.obj i).Opens) (ψ : (Scheme.Modules.pullback (preimageHom (D.map e) V)).obj F ⟶
      (Scheme.Modules.pullback (preimageHom (D.map e) V)).obj G)
    (hψ : IsStageDescent D c e φ V ψ)
    (hφ : (Scheme.Modules.pullback (D.map e ⁻¹ᵁ V).ι).map φk =
      canSplit (D.map e ⁻¹ᵁ V).ι (D.map e) (preimageHom (D.map e) V) rfl ψ) :
    (Scheme.Modules.pullback (c.π.app i ⁻¹ᵁ V).ι).map
        (canStep (c.π.app k) (D.map e) (c.π.app i) (c.w e) φk) =
      (Scheme.Modules.pullback (c.π.app i ⁻¹ᵁ V).ι).map φ := by
  refine pullback_map_eq_of_canStep_eq (c.π.app i ⁻¹ᵁ V).ι (c.π.app i)
    (preimageHom (c.π.app i) V) rfl ?_
  have hιe : (D.map e ⁻¹ᵁ V).ι ≫ D.map e = preimageHom (D.map e) V := rfl
  have hq1 : ((c.π.app i ⁻¹ᵁ V).ι ≫ c.π.app k) ≫ D.map e = preimageHom (c.π.app i) V := by
    rw [Category.assoc, c.w e]; rfl
  have hq2 : (coneRes D c e V ≫ (D.map e ⁻¹ᵁ V).ι) ≫ D.map e = preimageHom (c.π.app i) V := by
    rw [Category.assoc, hιe]; exact coneRes_comp_preimageHom D c e V
  have h4 : canStep (D.map e ⁻¹ᵁ V).ι (D.map e) (preimageHom (D.map e) V) hιe φk = ψ := by
    rw [canStep_eq_canMerge, hφ, canMerge_canSplit]
  refine (canStep_canStep (c.π.app i ⁻¹ᵁ V).ι (c.π.app k) (D.map e) _ (c.π.app i)
    (preimageHom (c.π.app i) V) rfl (c.w e) rfl hq1 φk).trans
      ((canStep_congr_hom (preimageRes_comp_ι (c.π.app k) (D.map e) (c.π.app i) (c.w e) V).symm
        (D.map e) (preimageHom (c.π.app i) V) hq1 hq2 φk).trans
      ((canStep_canStep (coneRes D c e V) (D.map e ⁻¹ᵁ V).ι (D.map e) _ (preimageHom (D.map e) V)
        (preimageHom (c.π.app i) V) rfl hιe (coneRes_comp_preimageHom D c e V) hq2 φk).symm.trans
        ?_))
  rw [h4]
  exact (canStep_eq_iff (coneRes D c e V) (preimageHom (D.map e) V) (preimageHom (c.π.app i) V)
    (coneRes_comp_preimageHom D c e V) ψ (limitRestrictHom D c φ V)).mpr hψ

/-- A morphism of the pullbacks to the limit of two modules of finite presentation on a
quasi-compact quasi-separated stage is `canStep` of a morphism at some stage over it. -/
theorem exists_canStep_eq_of_isLimit (hc : IsLimit c) (i : I)
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)]
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (φ : (Scheme.Modules.pullback (c.π.app i)).obj F ⟶
      (Scheme.Modules.pullback (c.π.app i)).obj G) :
    ∃ (j : I) (e : j ⟶ i)
      (φj : (Scheme.Modules.pullback (D.map e)).obj F ⟶
        (Scheme.Modules.pullback (D.map e)).obj G),
      canStep (c.π.app j) (D.map e) (c.π.app i) (c.w e) φj = φ := by
  let 𝒰 := (D.obj i).affineCover.finiteSubcover
  let V : 𝒰.I₀ → (D.obj i).Opens := fun a ↦ (𝒰.f a).opensRange
  have hV (x : D.obj i) : ∃ a, x ∈ V a := 𝒰.isOpenCover_opensRange.exists_mem x
  obtain ⟨k, e, ψ, hψ, hagree⟩ := exists_stage_descent_agree D c hc i F G φ V
    (fun a ↦ isAffineOpen_opensRange _)
    (fun W hW ↦ exists_isStageDescent_of_isAffineOpen D c hc i F G φ hW)
  obtain ⟨φk, hφk⟩ := exists_pullback_map_eq_canSplit D e F G V hV ψ hagree
  exact ⟨k, e, φk, hom_ext_of_pullback_cover (fun a ↦ c.π.app i ⁻¹ᵁ V a)
    (fun x ↦ hV (c.π.app i x)) fun a ↦
      pullback_map_canStep_eq_of_isStageDescent D c e φ φk (V a) (ψ a) (hψ a) (hφk a)⟩

/-- A morphism of the pullbacks to the limit of two modules of finite presentation on a
quasi-compact quasi-separated stage is the pullback of a morphism at some stage over it, through the
canonical isomorphisms. -/
theorem exists_map_of_pullback_canonical_of_isLimit (hc : IsLimit c) (i : I)
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)]
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (φ : (Scheme.Modules.pullback (c.π.app i)).obj F ⟶
      (Scheme.Modules.pullback (c.π.app i)).obj G) :
    ∃ (j : I) (e : j ⟶ i)
      (φj : (Scheme.Modules.pullback (D.map e)).obj F ⟶
        (Scheme.Modules.pullback (D.map e)).obj G),
      (Scheme.Modules.pullback (c.π.app j)).map φj ≫
          canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) G
        = canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) F ≫ φ := by
  obtain ⟨j, e, φj, h⟩ := exists_canStep_eq_of_isLimit D c hc i F G φ
  exact ⟨j, e, φj, (canStep_eq_iff _ _ _ _ _ _).mp h⟩

end Glue

/-! ### The index morphism universe -/

section IndexHomUniverse

open CategoryTheory.Functor CategoryTheory.Functor.FullImage

variable {I : Type u} [Category.{v} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)

/-- `exists_map_of_pullback_canonical_of_isLimit` for an index category with morphisms in any
universe. -/
theorem exists_map_of_pullback_canonical_of_isLimit' (hc : IsLimit c) (i : I)
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)]
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (φ : (Scheme.Modules.pullback (c.π.app i)).obj F ⟶
      (Scheme.Modules.pullback (c.π.app i)).obj G) :
    ∃ (j : I) (e : j ⟶ i)
      (φj : (Scheme.Modules.pullback (D.map e)).obj F ⟶
        (Scheme.Modules.pullback (D.map e)).obj G),
      (Scheme.Modules.pullback (c.π.app j)).map φj ≫
          canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) G
        = canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) F ≫ φ := by
  obtain ⟨j, gm, hgm⟩ := @exists_map_of_pullback_canonical_of_isLimit (FullImage D) _ _
    (ι D) _ (cone D c) (isLimitCone D hc) ⟨i⟩ ‹_› ‹_› F G ‹_› ‹_› φ
  refine ⟨j.as, hom D gm, ?_⟩
  exact exists_canonical_congr (c.π.app j.as) (map_hom D gm) (c.π.app i)
    (c.w (hom D gm)) ((cone D c).w gm) F G φ hgm

/-- `exists_map_of_pullback_canonical_of_isLimit'` with the canonical isomorphisms written out. -/
@[stacks 01ZR "descend_morphisms"]
theorem exists_map_of_pullback_of_isLimit (hc : IsLimit c) (i : I)
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)]
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (φ : (Scheme.Modules.pullback (c.π.app i)).obj F ⟶
      (Scheme.Modules.pullback (c.π.app i)).obj G) :
    ∃ (j : I) (e : j ⟶ i)
      (φj : (Scheme.Modules.pullback (D.map e)).obj F ⟶
        (Scheme.Modules.pullback (D.map e)).obj G),
      (Scheme.Modules.pullback (c.π.app j)).map φj ≫
          (Scheme.Modules.pullbackComp (c.π.app j) (D.map e)).hom.app G ≫
            (Scheme.Modules.pullbackCongr (c.w e)).hom.app G =
        (Scheme.Modules.pullbackComp (c.π.app j) (D.map e)).hom.app F ≫
          (Scheme.Modules.pullbackCongr (c.w e)).hom.app F ≫ φ := by
  obtain ⟨j, e, φj, heq⟩ := exists_map_of_pullback_canonical_of_isLimit' D c hc i F G φ
  refine ⟨j, e, φj, ?_⟩
  rw [canHom, canHom, Category.assoc] at heq
  exact heq

/-- A module of finite presentation on a cofiltered limit of quasi-compact quasi-separated schemes
with affine transition morphisms is the pullback of one on a stage. -/
@[stacks 01ZR "descend_modules"]
theorem exists_isFinitePresentation_pullback_iso_of_qcqs (hc : IsLimit c)
    [∀ j : I, CompactSpace (D.obj j)] [∀ j : I, QuasiSeparatedSpace (D.obj j)]
    (F : c.pt.Modules) [F.IsFinitePresentation] :
    ∃ (i : I) (Fᵢ : (D.obj i).Modules),
      Fᵢ.IsFinitePresentation ∧
        Nonempty (F ≅ (Scheme.Modules.pullback (c.π.app i)).obj Fᵢ) := by
  let i : I := IsCofiltered.nonempty.some
  have : IsAffineHom (c.π.app i) := EventualLimit.isAffineHom_π_app D c hc i
  have : CompactSpace c.pt := Scheme.compactSpace_of_isLimit' D c hc
  obtain ⟨H, G, hH, hG, φ, ⟨eF⟩⟩ :=
    exists_iso_cokernel_pullback (X := c.pt) (Y := D.obj i) (c.π.app i) F
  obtain ⟨j, e, φj, hφj⟩ := exists_map_of_pullback_of_isLimit D c hc i H G φ
  have := isFinitePresentation_pullback (D.map e) H
  have := isFinitePresentation_pullback (D.map e) G
  let E (K : (D.obj i).Modules) := (Scheme.Modules.pullbackComp (c.π.app j) (D.map e)).app K ≪≫
    (Scheme.Modules.pullbackCongr (c.w e)).app K
  let eC : cokernel ((Scheme.Modules.pullback (c.π.app j)).map φj) ≅ cokernel φ :=
    cokernel.mapIso _ _ (E H) (E G) hφj
  exact ⟨j, cokernel φj, isFinitePresentation_cokernel φj, ⟨eF ≪≫ eC.symm ≪≫
    (PreservesCokernel.iso (Scheme.Modules.pullback (c.π.app j)) φj).symm⟩⟩

end IndexHomUniverse

end DCAG.AlgebraicGeometry.ModuleLimits
