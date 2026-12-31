/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcHomSheafAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcHomSheaf
public import SchemeTheory.Descent.QcohCoalgebraTransfer
public import SchemeTheory.Descent.ZariskiHomAmalgamation

/-!
# The sheaf condition for a composite covering

A presheaf that satisfies the sheaf condition for a covering and for coverings of its members
satisfies it for the composite covering, under conditions of separatedness. This file also gives the
sheaf condition of the presheaf $T \mapsto \operatorname{Hom}(M_T, N_T)$ of morphisms of modules on
$S$ for Zariski coverings and for a faithfully flat morphism of affine schemes, over any scheme over
$S$.

## Main results

* `CT.Presieve.isSeparatedFor_of_factorsThru`: separatedness passes from a presieve to a presieve
  that it refines locally.
* `CT.Presieve.isSheafFor_of_bindArrows`: the sheaf condition for a composite covering.
* `AlgebraicGeometry.isSheafFor_presheafHom_zariski_over`: the sheaf condition for Zariski
  coverings.
* `AlgebraicGeometry.isSheafFor_presheafHom_over_mk`: the sheaf condition over `a : T ⟶ S` follows
  from that for the pullbacks of the modules to `T`.
* `AlgebraicGeometry.isSheafFor_presheafHom_specMap_over`: the sheaf condition for a faithfully flat
  morphism of affine schemes and quasi-coherent modules.

## References

* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

universe w v u

namespace CategoryTheory.Presieve

variable {C : Type*} [Category C] {P : Cᵒᵖ ⥤ Type w} {X : C}

/-- Restriction along `b` and then along `a` is restriction along `a ≫ b`. -/
private lemma map_op_map_op {A A' A'' : C} (a : A ⟶ A') (b : A' ⟶ A'') (s : P.obj (op A'')) :
    P.map a.op (P.map b.op s) = P.map (a ≫ b).op s := by
  rw [op_comp, P.map_comp, types_comp_apply]

/-- If `i ≫ e = g ≫ f` and `e` restricts `t` to `y`, then the restriction of `t` along `f` and then
`g` is the restriction of `y` along `i`. -/
private lemma map_op_map_op_eq_of_comp {A B C' D : C} {f : A ⟶ B} {g : D ⟶ A} {i : D ⟶ C'}
    {e : C' ⟶ B} (hcomm : i ≫ e = g ≫ f) {t : P.obj (op B)} {y : P.obj (op C')}
    (ht : P.map e.op t = y) : P.map g.op (P.map f.op t) = P.map i.op y := by
  rw [map_op_map_op, ← hcomm, ← map_op_map_op, ht]

/-- Let `P` be separated for `R`. If every arrow of `R` has a presieve on its source for which `P`
is separated and that factors through `T` along the arrow, then `P` is separated for `T`. -/
theorem isSeparatedFor_of_factorsThru {R T : Presieve X} (hR : R.IsSeparatedFor P)
    (h : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, R f →
      ∃ R' : Presieve Y, R'.IsSeparatedFor P ∧ R'.FactorsThruAlong T f) :
    T.IsSeparatedFor P := by
  intro x t₁ t₂ h₁ h₂
  refine hR.ext fun Y f hf ↦ ?_
  obtain ⟨R', hR', hfac⟩ := h hf
  refine hR'.ext fun Z g hg ↦ ?_
  obtain ⟨W, i, e, he, hcomm⟩ := hfac hg
  have key : ∀ t, x.IsAmalgamation t → P.map g.op (P.map f.op t) = P.map i.op (x e he) :=
    fun t ht ↦ map_op_map_op_eq_of_comp hcomm (ht e he)
  rw [key t₁ h₁, key t₂ h₂]

variable {I : Type*} {W : I → C}

/-- The presieve of the composites of the arrows of presieves `B j` on `W j` with morphisms
`u j : W j ⟶ X`. -/
def bindArrows (u : ∀ j, W j ⟶ X) (B : ∀ j, Presieve (W j)) : Presieve X :=
  fun _ h ↦ ∃ (j : I) (g : _ ⟶ W j), B j g ∧ h = g ≫ u j

/-- The composite `g ≫ u j` of an arrow `g` of `B j` with `u j` belongs to `bindArrows u B`. -/
lemma bindArrows_comp {u : ∀ j, W j ⟶ X} {B : ∀ j, Presieve (W j)} (j : I) {Z : C}
    {g : Z ⟶ W j} (hg : B j g) : bindArrows u B (g ≫ u j) :=
  ⟨j, g, hg, rfl⟩

/-- Amalgamations `t j` of the restrictions of a compatible family to the `B j` are compatible. -/
private theorem compatible_of_bindArrows {u : ∀ j, W j ⟶ X} {B : ∀ j, Presieve (W j)}
    {R : Presieve X} (hmem' : ∀ (j : I) ⦃Z : C⦄ ⦃g : Z ⟶ W j⦄, B j g → R (g ≫ u j))
    (hBsep : ∀ (j : I) ⦃Q : C⦄ (c : Q ⟶ W j),
      ∃ R' : Presieve Q, R'.IsSeparatedFor P ∧ R'.FactorsThruAlong (B j) c)
    {x : FamilyOfElements P R} (hx : x.Compatible) {t : ∀ j, P.obj (op (W j))}
    (ht : ∀ (j : I) ⦃Z : C⦄ (g : Z ⟶ W j) (hg : B j g),
      P.map g.op (t j) = x (g ≫ u j) (hmem' j hg)) :
    Arrows.Compatible P u t := by
  intro j₁ j₂ Q c₁ c₂ hc
  obtain ⟨R₁, hR₁, hfac₁⟩ := hBsep j₁ c₁
  refine hR₁.ext fun Q' d hd ↦ ?_
  obtain ⟨V, i, e, he, hcomm⟩ := hfac₁ hd
  obtain ⟨R₂, hR₂, hfac₂⟩ := hBsep j₂ (d ≫ c₂)
  refine hR₂.ext fun Q'' d' hd' ↦ ?_
  obtain ⟨V', i', e', he', hcomm'⟩ := hfac₂ hd'
  rw [map_op_map_op d c₁, map_op_map_op d c₂]
  rw [map_op_map_op_eq_of_comp (f := d ≫ c₁) (by rw [Category.assoc, hcomm]) (ht j₁ e he),
    map_op_map_op_eq_of_comp (f := d ≫ c₂) hcomm' (ht j₂ e' he')]
  exact hx (d' ≫ i) i' (hmem' j₁ he) (hmem' j₂ he')
    (by simp only [Category.assoc, reassoc_of% hcomm, reassoc_of% hcomm', hc])

/-- Let `u j : W j ⟶ X` be a family of morphisms, `B j` a presieve on `W j`, and `R` a presieve on
`X` that contains the composites of the arrows of the `B j` with the `u j`. Then `P` is a sheaf for
`R` if it is a sheaf for the family `u` and for each `B j`, and if it is separated for a refinement
of `B j` over every object over `W j` and for a refinement of the composites over the source of
every arrow of `R`. -/
theorem isSheafFor_of_bindArrows (u : ∀ j, W j ⟶ X) (B : ∀ j, Presieve (W j)) (R : Presieve X)
    (hU : IsSheafFor P (ofArrows W u)) (hB : ∀ j, IsSheafFor P (B j))
    (hmem : bindArrows u B ≤ R)
    (hBsep : ∀ (j : I) ⦃Q : C⦄ (c : Q ⟶ W j),
      ∃ R' : Presieve Q, R'.IsSeparatedFor P ∧ R'.FactorsThruAlong (B j) c)
    (hRsep : ∀ ⦃Q : C⦄ ⦃h : Q ⟶ X⦄, R h →
      ∃ R' : Presieve Q, R'.IsSeparatedFor P ∧ R'.FactorsThruAlong (bindArrows u B) h) :
    IsSheafFor P R := by
  have hmem' : ∀ (j : I) ⦃Z : C⦄ ⦃g : Z ⟶ W j⦄, B j g → R (g ≫ u j) :=
    fun j _ g hg ↦ hmem _ _ (bindArrows_comp j hg)
  rw [← isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  constructor
  · refine isSeparatedFor_of_factorsThru hU.isSeparatedFor ?_
    rintro Z f ⟨j⟩
    exact ⟨B j, (hB j).isSeparatedFor, fun Z' g hg ↦ ⟨_, 𝟙 _, _, hmem' j hg, by simp⟩⟩
  · intro x hx
    have hy : ∀ j : I, ∃ t, ∀ ⦃Z : C⦄ (g : Z ⟶ W j) (hg : B j g),
        P.map g.op t = x (g ≫ u j) (hmem' j hg) := by
      intro j
      refine ((hB j) (fun Z g hg ↦ x (g ≫ u j) (hmem' j hg)) ?_).exists
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hcomm
      exact hx g₁ g₂ (hmem' j h₁) (hmem' j h₂) (by rw [← Category.assoc, hcomm, Category.assoc])
    choose t ht using hy
    have hcompat := compatible_of_bindArrows hmem' hBsep hx ht
    obtain ⟨s, hs⟩ := ((isSheafFor_arrows_iff (P := P) (π := u)).1 hU t hcompat).exists
    refine ⟨s, fun Q h hh ↦ ?_⟩
    obtain ⟨R', hR', hfac⟩ := hRsep hh
    refine hR'.ext fun Q' d hd ↦ ?_
    obtain ⟨V, i, e, ⟨j, g, hg, rfl⟩, hcomm⟩ := hfac hd
    rw [map_op_map_op_eq_of_comp (y := x (g ≫ u j) (hmem' j hg)) hcomm
      (by rw [← map_op_map_op, hs j, ht j g hg])]
    exact (hx d i hh (hmem' j hg) hcomm.symm).symm

end CategoryTheory.Presieve

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- The sieve on an object `Y` of the schemes over `S` generated by a family of morphisms to
`Y.left` corresponds to the sieve on `Y.left` generated by the family. -/
lemma overEquiv_symm_ofArrows_over (Y : Over S) {I : Type*} {U : I → Scheme.{u}}
    (u : ∀ i, U i ⟶ Y.left) :
    (Sieve.overEquiv Y).symm (Sieve.generate (Presieve.ofArrows U u)) =
      Sieve.generate (Presieve.ofArrows (fun i ↦ Over.mk (u i ≫ Y.hom))
        (fun i ↦ (Over.homMk (u i) : Over.mk (u i ≫ Y.hom) ⟶ Y))) :=
  (OrderIso.symm_apply_eq _).mpr (Sieve.overEquiv_ofArrows
    (fun i ↦ Over.mk (u i ≫ Y.hom)) (fun i ↦ (Over.homMk (u i) : Over.mk (u i ≫ Y.hom) ⟶ Y))).symm

/-- For sheaves of modules `M` and `N` on `S` and a scheme `Y` over `S`, the presheaf of morphisms
satisfies the sheaf condition for every Zariski covering family of `Y`. -/
theorem isSheafFor_presheafHom_zariski_over (M N : S.Modules) (Y : Over S) {I : Type*}
    {U : I → Scheme.{u}} (u : ∀ i, U i ⟶ Y.left)
    (hu : Presieve.ofArrows U u ∈ Scheme.zariskiPrecoverage.{u} Y.left) :
    Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom M N)
      (Presieve.ofArrows (fun i ↦ Over.mk (u i ≫ Y.hom))
        (fun i ↦ (Over.homMk (u i) : Over.mk (u i ≫ Y.hom) ⟶ Y))) := by
  rw [Presieve.isSheafFor_iff_generate, ← overEquiv_symm_ofArrows_over Y u]
  have hz := isSheaf_presheafHom_zariski (S := S) M N
  rw [isSheaf_iff_isSheaf_of_type] at hz
  exact hz _ (GrothendieckTopology.overEquiv_symm_mem_over _ _ _
    (Precoverage.generate_mem_toGrothendieck hu))

/-- Let `a : T ⟶ S` be a morphism and `R` a sieve on `T`. If the presheaf of morphisms of the
pullbacks of `M` and `N` to `T` satisfies the sheaf condition for `R`, then so does the presheaf of
morphisms of `M` and `N` over `a`. -/
theorem isSheafFor_presheafHom_over_mk {T : Scheme.{u}} (a : T ⟶ S) (R : Sieve T)
    (M N : S.Modules)
    (h : Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom
        ((Scheme.Modules.pullback a).obj M) ((Scheme.Modules.pullback a).obj N))
      ((Sieve.overEquiv (Over.mk (𝟙 T))).symm R).arrows) :
    Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom M N)
      ((Sieve.overEquiv (Over.mk a)).symm R).arrows := by
  change Presieve.IsSheafFor
    (modulePullbackPseudofunctor.presheafHom
      ((modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.obj M)
      ((modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.obj N))
    ((Sieve.overEquiv (Over.mk (𝟙 T))).symm R).arrows at h
  rw [← Presieve.isSheafFor_iff_of_iso
      (modulePullbackPseudofunctor.overMapCompPresheafHomIso M N a),
    Presieve.isSheafFor_over_map_op_comp_iff (X' := Over.mk a)
      (e := Over.isoMk (Iso.refl _))] at h
  convert! h
  refine le_antisymm ?_ ?_
  · intro Y f hf
    exact ⟨Over.mk f.left, Over.homMk f.left, Over.homMk (𝟙 _) (by simpa using Over.w f),
      hf, by cat_disch⟩
  · rintro X b ⟨Y, c, d, hd, fac⟩
    replace fac := (Over.forget _).congr_map fac
    simp only [Over.forget_obj, Over.map_obj_left, Over.mk_left, Over.forget_map, Over.comp_left,
      Over.isoMk_inv_left, Iso.refl_inv, Category.comp_id, Over.map_map_left] at fac
    change R.arrows b.left
    rw [fac]
    exact R.downward_closed hd d.left

/-- The version of `isSheafFor_presheafHom_over_mk` for a family of morphisms to `T`. -/
theorem isSheafFor_presheafHom_ofArrows_over_mk {T : Scheme.{u}} (a : T ⟶ S) (M N : S.Modules)
    {I : Type*} {U : I → Scheme.{u}} (u : ∀ i, U i ⟶ T)
    (h : Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom
        ((Scheme.Modules.pullback a).obj M) ((Scheme.Modules.pullback a).obj N))
      (Presieve.ofArrows (fun i ↦ Over.mk (u i))
        (fun i ↦ (Over.homMk (u i) : Over.mk (u i) ⟶ Over.mk (𝟙 T))))) :
    Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom M N)
      (Presieve.ofArrows (fun i ↦ Over.mk (u i ≫ (Over.mk a).hom))
        (fun i ↦ (Over.homMk (u i) : Over.mk (u i ≫ (Over.mk a).hom) ⟶ Over.mk a))) := by
  rw [Presieve.isSheafFor_iff_generate, ← overEquiv_symm_ofArrows_over (Over.mk a) u]
  refine isSheafFor_presheafHom_over_mk a (Sieve.ofArrows U u) M N ?_
  rw [overEquiv_symm_ofArrows u]
  exact (Presieve.isSheafFor_iff_generate _).1 h

/-- Let `φ : R₀ ⟶ B₀` be a faithfully flat map of commutative rings, `a : Spec R₀ ⟶ S` a morphism,
and `M` and `N` quasi-coherent modules on `S`. The presheaf of morphisms of `M` and `N` satisfies
the sheaf condition for `Spec.map φ` over `a`. -/
theorem isSheafFor_presheafHom_specMap_over {R₀ B₀ : CommRingCat.{u}} (φ : R₀ ⟶ B₀)
    (hφ : φ.hom.FaithfullyFlat) (a : Spec R₀ ⟶ S) (M N : S.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom M N)
      (Presieve.ofArrows (fun _ : PUnit.{1} ↦ Over.mk (Spec.map φ ≫ (Over.mk a).hom))
        (fun _ ↦ (Over.homMk (Spec.map φ) :
          Over.mk (Spec.map φ ≫ (Over.mk a).hom) ⟶ Over.mk a))) := by
  have : ((Scheme.Modules.pullback a).obj M).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback a M inferInstance
  have : ((Scheme.Modules.pullback a).obj N).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback a N inferInstance
  refine isSheafFor_presheafHom_ofArrows_over_mk a M N (fun _ : PUnit.{1} ↦ Spec.map φ) ?_
  exact (Pseudofunctor.bijective_toDescentData_map_iff
    (F := modulePullbackPseudofunctor) (fun _ : PUnit.{1} ↦ Spec.map φ) _ _).mp
    (DCAG.Descent.bijective_toDescentData_map_specMap φ hφ _ _)

end AlgebraicGeometry
