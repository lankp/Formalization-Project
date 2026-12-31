/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.ModuleColimit
import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.LinearMapDescent
import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.SubringDescent
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Defs
public import Preliminaries.CommutativeAlgebra.Module.Factorization
public import Preliminaries.CommutativeAlgebra.MittagLeffler.TensorProduct

/-!
# Characterizations of Mittag-Leffler modules

Let `M` be the colimit of a directed system of finitely presented modules.

## Main definitions

* `DCAG.MittagLeffler.PresentingSystem.freeProj`: the free module on `M` mapping onto `M`.
* `DCAG.MittagLeffler.PresentingSystem.sys`: the members of a system of finitely presented modules
  with colimit `M`.
* `DCAG.MittagLeffler.PresentingSystem.trans`: its transition maps.
* `DCAG.MittagLeffler.PresentingSystem.toM`: its maps to `M`.

## Main results

* `CategoryTheory.Functor.tfae_isMittagLefflerSystem`: five equivalent conditions, among them that
  `M` is Mittag-Leffler and that the system is.
* `Module.mittagLeffler_iff_forall_finite_free`: the Mittag-Leffler condition needs to be tested
  only on maps from finite free modules.

## References

* [Stacks Project, Tag 059E](https://stacks.math.columbia.edu/tag/059E)
* [Stacks Project, Tag 05CP](https://stacks.math.columbia.edu/tag/05CP)
-/

@[expose] public section

universe v

universe u w

open CategoryTheory Limits
open scoped TensorProduct

namespace DCAG.MittagLeffler.SystemCriterion

/-! ### Generalities on a system of modules over a preorder -/

section Preorder

variable {R : Type u} [CommRing R] {J : Type w} [Preorder J] {F : J ⥤ ModuleCat.{w} R}

/-- Two composites of transition maps with the same source and target agree. -/
private theorem map_eq_comp {i j k : J} (u : i ⟶ j) (v : j ⟶ k) (w : i ⟶ k) :
    F.map w = F.map u ≫ F.map v := by
  rw [← F.map_comp]; congr 1

/-- A leg of a cocone absorbs the transition maps. -/
private theorem ι_app_map (c : Cocone F) {i j : J} (u : i ⟶ j) (y : F.obj i) :
    c.ι.app j (F.map u y) = c.ι.app i y := congr($(c.w u) y)

/-- `F`, read as an unbundled directed system of `R`-modules. -/
private theorem directedSystem_map (F : J ⥤ ModuleCat.{w} R) :
    DirectedSystem (fun i ↦ (F.obj i : Type w)) fun _ _ h ↦ (F.map (homOfLE h)).hom := by
  refine ⟨fun _ y ↦ by simp, fun _ _ _ hij hjk y ↦ ?_⟩
  exact (congr($(map_eq_comp (F := F) (homOfLE hij) (homOfLE hjk)
    (homOfLE (hij.trans hjk))) y)).symm

end Preorder

/-! ### Domination -/

section Domination

variable {R : Type u} [CommRing R]

/-- The kernel of a tensored composite is the preimage of the kernel of its second factor. -/
private theorem ker_rTensor_comp {A B E : ModuleCat.{w} R} (e : E ⟶ A) (a : A ⟶ B)
    (T : ModuleCat.{w} R) :
    LinearMap.ker ((e ≫ a).hom.rTensor T) =
      (LinearMap.ker (a.hom.rTensor T)).comap (e.hom.rTensor T) := by
  rw [ModuleCat.hom_comp, LinearMap.rTensor_comp, LinearMap.ker_comp]

/-- A map which factors through another is dominated by it: `a = b ≫ h` implies that `a ⊗ id_T`
kills whatever `b ⊗ id_T` kills. -/
private theorem ker_rTensor_le_of_eq_comp {A B D : ModuleCat.{w} R} {a : A ⟶ B} {b : A ⟶ D}
    {h : D ⟶ B} (hab : a = b ≫ h) (T : ModuleCat.{w} R) :
    LinearMap.ker (b.hom.rTensor T) ≤ LinearMap.ker (a.hom.rTensor T) := by
  rw [hab, ModuleCat.hom_comp, LinearMap.rTensor_comp]
  exact LinearMap.ker_le_ker_comp _ _

/-- Domination is stable under precomposition. -/
private theorem ker_rTensor_comp_le_of_ker_rTensor_le {A B D E : ModuleCat.{w} R} (e : E ⟶ A)
    {a : A ⟶ B} {b : A ⟶ D} (T : ModuleCat.{w} R)
    (h : LinearMap.ker (a.hom.rTensor T) ≤ LinearMap.ker (b.hom.rTensor T)) :
    LinearMap.ker ((e ≫ a).hom.rTensor T) ≤ LinearMap.ker ((e ≫ b).hom.rTensor T) := by
  rw [ker_rTensor_comp, ker_rTensor_comp]
  exact Submodule.comap_mono h

/-- Let `A` be finite and `B` of finite presentation. If `ker(f ⊗ T) ⊆ ker(g ⊗ T)` for all modules
`T`, that is, `f : A ⟶ B` dominates `g : A ⟶ D`, then `g` factors through `f` ([Stacks, Tag
059D]). -/
private theorem exists_eq_comp_of_forall_ker_rTensor_le [Small.{w} R] {A B D : ModuleCat.{w} R}
    [Module.Finite R A] [Module.FinitePresentation R B] (f : A ⟶ B) (g : A ⟶ D)
    (h : ∀ T : ModuleCat.{w} R,
      LinearMap.ker (f.hom.rTensor T) ≤ LinearMap.ker (g.hom.rTensor T)) :
    ∃ k : B ⟶ D, g = f ≫ k := by
  have : Module.FinitePresentation R ((B : Type w) ⧸ LinearMap.range f.hom) :=
    Module.finitePresentation_of_surjective (LinearMap.range f.hom).mkQ
      (Submodule.mkQ_surjective _) (by rw [Submodule.ker_mkQ]; exact Submodule.fg_range _)
  obtain ⟨k, hk⟩ := (LinearMap.forall_ker_rTensor_le_iff_exists_eq_comp f.hom g.hom).1
    fun T _ _ ↦ h (ModuleCat.of R T)
  exact ⟨ModuleCat.ofHom k, ModuleCat.hom_ext hk⟩

end Domination

/-! ### Presenting a finitely presented module -/

section Presentation

variable {R : Type u} [CommRing R]

/-- A finitely presented module is the quotient of a finite free module by a finitely generated
submodule. -/
private theorem exists_surjective_fin (P : Type w) [AddCommGroup P] [Module R P]
    [Module.FinitePresentation R P] :
    ∃ (n : ℕ) (π : (Fin n → R) →ₗ[R] P), Function.Surjective π ∧ (LinearMap.ker π).FG := by
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R P
  refine ⟨n, e.symm.toLinearMap ∘ₗ K.mkQ, e.symm.surjective.comp K.mkQ_surjective, ?_⟩
  rwa [LinearMap.ker_comp_of_ker_eq_bot _ e.symm.ker, Submodule.ker_mkQ]

end Presentation

/-! ### Directed colimits of modules -/

section Colimit

variable {R : Type u} [CommRing R] {J : Type w} [Preorder J] [IsDirectedOrder J]
  {F : J ⥤ ModuleCat.{w} R} {c : Cocone F}

/-- Any finite family of indices of a directed preorder has an upper bound which also dominates a
prescribed index. -/
private theorem exists_ub {n : ℕ} (kk : Fin n → J) (i : J) : ∃ l : J, i ≤ l ∧ ∀ t, kk t ≤ l := by
  classical
  have : Nonempty J := ⟨i⟩
  obtain ⟨l, hl⟩ := Finset.exists_le (insert i (Finset.univ.image kk))
  exact ⟨l, hl i (by simp), fun t ↦ hl _ (by simp)⟩

omit [IsDirectedOrder J] in
/-- The colimit of a directed system of modules is its unbundled `Module.DirectLimit`, compatibly
with the legs of the cocone. -/
private theorem exists_linearEquiv_directLimit [DecidableEq J] (hc : IsColimit c) :
    ∃ e : (c.pt : Type w) ≃ₗ[R] Module.DirectLimit (fun i ↦ (F.obj i : Type w))
        (fun _ _ h ↦ (F.map (homOfLE h)).hom),
      ∀ (i : J) (y : F.obj i), e (c.ι.app i y) = Module.DirectLimit.of R J _ _ i y := by
  have := directedSystem_map F
  have hd : @IsColimit J _ (ModuleCat.{w} R) _ F
      (ModuleCat.directLimitCocone (fun i ↦ (F.obj i : Type w))
        (fun _ _ h ↦ (F.map (homOfLE h)).hom)) :=
    ModuleCat.directLimitIsColimit _ _
  exact ⟨(hc.coconePointUniqueUpToIso hd).toLinearEquiv,
    fun i y ↦ congr($(hc.comp_coconePointUniqueUpToIso_hom hd i) y)⟩

/-- The legs of a colimit cocone of a directed system of modules are jointly surjective. -/
private theorem exists_ι_app_eq [Nonempty J] (hc : IsColimit c) (x : c.pt) :
    ∃ (i : J) (y : F.obj i), c.ι.app i y = x := by
  classical
  obtain ⟨e, he⟩ := exists_linearEquiv_directLimit hc
  obtain ⟨i, y, hy⟩ := Module.DirectLimit.exists_of (e x)
  exact ⟨i, y, e.injective ((he i y).trans hy)⟩

/-- An element of a member of a directed system which is killed by its leg into the colimit is
killed by some transition map. -/
private theorem exists_map_eq_zero (hc : IsColimit c) (i : J) (y : F.obj i)
    (hy : c.ι.app i y = 0) : ∃ (k : J) (v : i ⟶ k), (F.map v) y = 0 := by
  classical
  have := directedSystem_map F
  obtain ⟨e, he⟩ := exists_linearEquiv_directLimit hc
  obtain ⟨k, hik, hk⟩ := Module.DirectLimit.of.zero_exact
    (show Module.DirectLimit.of R J (fun i ↦ (F.obj i : Type w))
        (fun _ _ h ↦ (F.map (homOfLE h)).hom) i y = 0 by rw [← he i y, hy, map_zero])
  exact ⟨k, homOfLE hik, hk⟩

/-- `Ker(f i)` is the union of the kernels of the transition maps out of `i`, in the strong form: a
finitely generated submodule of `Ker(f i)` is killed by a single transition map. -/
private theorem exists_map_eq_zero_of_fg (hc : IsColimit c) {i : J} {N : Submodule R (F.obj i)}
    (hN : N.FG) (hNc : N ≤ LinearMap.ker (c.ι.app i).hom) :
    ∃ (k : J) (v : i ⟶ k), N ≤ LinearMap.ker (F.map v).hom := by
  classical
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hN
  choose kk vv hvv using fun t ↦ exists_map_eq_zero hc i (s t)
    (hNc (hs.le (Submodule.subset_span ⟨t, rfl⟩)))
  obtain ⟨l, hil, hkl⟩ := exists_ub kk i
  refine ⟨l, homOfLE hil, hs ▸ Submodule.span_le.2 ?_⟩
  rintro x ⟨t, rfl⟩
  have := congr($(map_eq_comp (F := F) (vv t) (homOfLE (hkl t)) (homOfLE hil)) (s t))
  simp only [SetLike.mem_coe, LinearMap.mem_ker, this, ModuleCat.comp_apply, hvv t, map_zero]

/-- An element killed by `M i ⊗ T → M ⊗ T` is killed by `M i ⊗ T → M k ⊗ T` for some `k`. -/
private theorem exists_map_rTensor_eq_zero (hc : IsColimit c) (T : ModuleCat.{w} R) (i : J)
    (x : F.obj i ⊗[R] T) (hx : (c.ι.app i).hom.rTensor T x = 0) :
    ∃ (k : J) (v : i ⟶ k), (F.map v).hom.rTensor T x = 0 := by
  classical
  have := directedSystem_map F
  obtain ⟨e, he⟩ := exists_linearEquiv_directLimit hc
  have h0 : (Module.DirectLimit.of R J (fun i ↦ (F.obj i : Type w))
      (fun _ _ h ↦ (F.map (homOfLE h)).hom) i).rTensor (T : Type w) x = 0 := by
    rw [show Module.DirectLimit.of R J _ _ i = (e : (c.pt : Type w) →ₗ[R] _) ∘ₗ (c.ι.app i).hom from
      LinearMap.ext fun y ↦ (he i y).symm, LinearMap.rTensor_comp_apply, hx, map_zero]
  have h1 := TensorProduct.directLimitLeft_rTensor_of
    (fun _ _ h ↦ (F.map (homOfLE h)).hom) (T : Type w) x
  rw [h0, map_zero] at h1
  obtain ⟨k, hik, hk⟩ := Module.DirectLimit.of.zero_exact h1.symm
  exact ⟨k, homOfLE hik, hk⟩

/-- A map from a finite free module to the colimit factors through a stage. -/
private theorem exists_comp_eq_of_free [Nonempty J] (hc : IsColimit c) {n : ℕ}
    (g : (Fin n → R) →ₗ[R] (c.pt : Type w)) :
    ∃ (k : J) (φ : (Fin n → R) →ₗ[R] (F.obj k : Type w)), (c.ι.app k).hom ∘ₗ φ = g := by
  classical
  choose ii y hy using fun t ↦ exists_ι_app_eq hc (g (Pi.basisFun R (Fin n) t))
  obtain ⟨k, -, hkk⟩ := exists_ub ii (Classical.arbitrary J)
  refine ⟨k, (Pi.basisFun R (Fin n)).constr ℕ fun t ↦ F.map (homOfLE (hkk t)) (y t),
    (Pi.basisFun R (Fin n)).ext fun t ↦ ?_⟩
  simpa [Module.Basis.constr_basis] using
    (ι_app_map c (homOfLE (hkk t)) (y t)).trans (hy t)

/-- A map from a finitely presented module to the colimit factors through a stage. -/
private theorem exists_comp_eq_of_finitePresentation [Nonempty J] (hc : IsColimit c)
    (P : ModuleCat.{w} R) [Module.FinitePresentation R P] (g : P ⟶ c.pt) :
    ∃ (k : J) (h : P ⟶ F.obj k), h ≫ c.ι.app k = g := by
  obtain ⟨n, π, hπ, hK⟩ := exists_surjective_fin (R := R) (P : Type w)
  obtain ⟨k, φ, hφ⟩ := exists_comp_eq_of_free hc (g.hom ∘ₗ π)
  obtain ⟨l, v, hv⟩ := exists_map_eq_zero_of_fg hc (N := (LinearMap.ker π).map φ) (hK.map φ)
    (by
      rintro _ ⟨z, hz, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      have h1 := LinearMap.congr_fun hφ z
      rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero] at h1)
  obtain ⟨h, hh⟩ := LinearMap.exists_comp_eq_of_ker_le hπ (g := (F.map v).hom ∘ₗ φ)
    (by rw [LinearMap.ker_comp]; exact Submodule.map_le_iff_le_comap.1 hv)
  refine ⟨l, ModuleCat.ofHom h, ModuleCat.hom_ext (LinearMap.ext ?_)⟩
  refine hπ.forall.2 fun z ↦ ?_
  have h1 : h (π z) = F.map v (φ z) := congr($hh z)
  simpa [h1, ι_app_map c v (φ z)] using LinearMap.congr_fun hφ z

/-- Two maps from a finitely generated module into a member of the system which agree in the
colimit agree after some transition map. -/
private theorem exists_map_comp_eq_of_comp_ι_eq (hc : IsColimit c) {P : ModuleCat.{w} R}
    [Module.Finite R P] {i : J} (a b : P ⟶ F.obj i) (hab : a ≫ c.ι.app i = b ≫ c.ι.app i) :
    ∃ (k : J) (v : i ⟶ k), a ≫ F.map v = b ≫ F.map v := by
  obtain ⟨k, v, hv⟩ := exists_map_eq_zero_of_fg hc (N := LinearMap.range (a.hom - b.hom))
    (Submodule.fg_range _) (by
      rintro _ ⟨z, rfl⟩
      simpa [sub_eq_zero] using congr($hab z))
  refine ⟨k, v, ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)⟩
  have := LinearMap.mem_ker.1 (hv ⟨z, rfl⟩)
  simp only [LinearMap.sub_apply, map_sub, sub_eq_zero] at this
  simpa using this

end Colimit

/-! ### From `(1)` to `(2)` -/

section Heart

variable {R : Type u} [CommRing R] {J : Type w} [Preorder J] [IsDirectedOrder J] [Nonempty J]
  {F : J ⥤ ModuleCat.{w} R} [∀ i, Module.FinitePresentation R (F.obj i)] {c : Cocone F}

/-- If the map `M i → M` factors through a map `g : M i → Q` to a finitely presented module, then
some transition map `M i → M j` factors through `g`. -/
private theorem exists_map_eq_comp (hc : IsColimit c) {i : J} {Q : ModuleCat.{w} R}
    [Module.FinitePresentation R Q] {g : F.obj i ⟶ Q} {k : Q ⟶ c.pt} (hk : c.ι.app i = g ≫ k) :
    ∃ (l : J) (u : i ⟶ l) (h : Q ⟶ F.obj l), F.map u = g ≫ h := by
  obtain ⟨j, h, hh⟩ := exists_comp_eq_of_finitePresentation hc Q k
  obtain ⟨m, him, hjm⟩ := IsDirected.directed (r := (· ≤ ·)) i j
  obtain ⟨l, v, hv⟩ := exists_map_comp_eq_of_comp_ι_eq hc
    (g ≫ h ≫ F.map (homOfLE hjm)) (F.map (homOfLE him))
    (by simp only [Category.assoc, c.w, hh]; exact hk.symm)
  exact ⟨l, homOfLE him ≫ v, h ≫ F.map (homOfLE hjm) ≫ F.map v, by
    rw [F.map_comp, ← hv]; simp⟩

omit [IsDirectedOrder J] [Nonempty J] [∀ i, Module.FinitePresentation R (F.obj i)] in
/-- If the inverse system `Hom (M i, ∏ M s)` is Mittag-Leffler, then for every `i` there is `j ≥ i`
such that `M i → M j` factors through `M i → M k` for every `k ≥ i`. -/
private theorem exists_map_eq_comp_of_isMittagLeffler
    (h : (F.op ⋙ yoneda.obj (ModuleCat.of R (∀ s : J, F.obj s))).IsMittagLeffler) (i₀ : J) :
    ∃ (j : J) (u : i₀ ⟶ j), ∀ (k : J) (v : i₀ ⟶ k),
      ∃ h : F.obj k ⟶ F.obj j, F.map u = F.map v ≫ h := by
  classical
  obtain ⟨jo, fo, hml⟩ := h (Opposite.op i₀)
  obtain ⟨j₀⟩ := jo
  refine ⟨j₀, fo.unop, fun k₀ v ↦ ?_⟩
  set ψ : F.obj j₀ ⟶ ModuleCat.of R (∀ s : J, (F.obj s : Type w)) :=
    ModuleCat.ofHom (LinearMap.single R (fun s : J ↦ (F.obj s : Type w)) j₀)
  set p : ModuleCat.of R (∀ s : J, (F.obj s : Type w)) ⟶ F.obj j₀ :=
    ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun s : J ↦ (F.obj s : Type w)) j₀)
  have hψp : ψ ≫ p = 𝟙 (F.obj j₀) :=
    ModuleCat.hom_ext (LinearMap.proj_comp_single_same R (fun s : J ↦ (F.obj s : Type w)) j₀)
  obtain ⟨χ, hχ⟩ := hml v.op ⟨ψ, rfl⟩
  refine ⟨χ ≫ p, ?_⟩
  rw [← Category.assoc, show F.map v ≫ χ = F.map fo.unop ≫ ψ from hχ, Category.assoc, hψp,
    Category.comp_id]

end Heart

open Classical in
private theorem _root_.CategoryTheory.Functor.tfae_isMittagLefflerSystem_aux {R : Type u}
    [CommRing R] {J : Type w} [Preorder J] {F : J ⥤ ModuleCat.{w} R}
    [∀ (i : J), Module.FinitePresentation R (↑(F.obj i) : Type w)] {c : Cocone F}
    (tfae_1_to_2 : (∀ (P : ModuleCat R) [Module.FinitePresentation R (↑P : Type w)] (f : P ⟶ c.pt),
        ∃ (Q : ModuleCat R) (_ : Module.FinitePresentation R (↑Q : Type w)) (g : P ⟶ Q),
          ∀ (T : ModuleCat R),
            (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom f)).ker =
              (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom g)).ker) →
      ∀ (i : J),
        ∃ (j : J) (u : i ⟶ j),
          ∀ (T : ModuleCat R),
            (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (c.ι.app i))).ker ≤
              (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (F.map u))).ker)
    (tfae_2_to_1 : (∀ (i : J),
        ∃ (j : J) (u : i ⟶ j),
          ∀ (T : ModuleCat R),
            (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (c.ι.app i))).ker ≤
              (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (F.map u))).ker) →
      ∀ (P : ModuleCat R) [Module.FinitePresentation R (↑P : Type w)] (f : P ⟶ c.pt),
        ∃ (Q : ModuleCat R) (_ : Module.FinitePresentation R (↑Q : Type w)) (g : P ⟶ Q),
          ∀ (T : ModuleCat R),
            (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom f)).ker =
              (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom g)).ker)
    (tfae_2_to_3 : (∀ (i : J),
        ∃ (j : J) (u : i ⟶ j),
          ∀ (T : ModuleCat R),
            (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (c.ι.app i))).ker ≤
              (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (F.map u))).ker) →
      ∀ (i : J),
        ∃ (j : J) (u : i ⟶ j),
          ∀ (k : J) (v : i ⟶ k), ∃ (h : F.obj k ⟶ F.obj j), F.map u = F.map v ≫ h)
    (tfae_3_to_2 : (∀ (i : J),
        ∃ (j : J) (u : i ⟶ j),
          ∀ (k : J) (v : i ⟶ k), ∃ (h : F.obj k ⟶ F.obj j), F.map u = F.map v ≫ h) →
      ∀ (i : J),
        ∃ (j : J) (u : i ⟶ j),
          ∀ (T : ModuleCat R),
            (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (c.ι.app i))).ker ≤
              (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (F.map u))).ker) :
    [∀ (P : ModuleCat R) [Module.FinitePresentation R (↑P : Type w)] (f : P ⟶ c.pt),
        ∃ (Q : ModuleCat R) (_ : Module.FinitePresentation R (↑Q : Type w)) (g : P ⟶ Q),
          ∀ (T : ModuleCat R),
            (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom f)).ker =
              (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom g)).ker,
      ∀ (i : J),
        ∃ (j : J) (u : i ⟶ j),
          ∀ (T : ModuleCat R),
            (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (c.ι.app i))).ker ≤
              (LinearMap.rTensor (↑T : Type w) (ModuleCat.Hom.hom (F.map u))).ker,
      ∀ (i : J),
        ∃ (j : J) (u : i ⟶ j),
          ∀ (k : J) (v : i ⟶ k), ∃ (h : F.obj k ⟶ F.obj j), F.map u = F.map v ≫ h,
      F.IsMittagLefflerSystem,
      (F.op ⋙ yoneda.obj ↧((s : J) → (↑(F.obj s) : Type w))).IsMittagLeffler].TFAE := by
  classical
  tfae_have 3 → 4 := by
    intro h3
    refine ⟨fun j ↦ inferInstance, fun N jo ↦ ?_⟩
    obtain ⟨i₀⟩ := jo
    obtain ⟨j₀, u, hu⟩ := h3 i₀
    refine ⟨Opposite.op j₀, u.op, fun ko g ↦ ?_⟩
    rintro x ⟨ψ, rfl⟩
    obtain ⟨h, hh⟩ := hu ko.unop g.unop
    refine ⟨h ≫ ψ, ?_⟩
    simp only [Functor.comp_map, Functor.op_map, yoneda_obj_map, Quiver.Hom.unop_op]
    rw [hh]
    simp
  tfae_have 4 → 5 := fun h4 ↦ h4.2 _
  tfae_have 5 → 3 := exists_map_eq_comp_of_isMittagLeffler
  tfae_finish

/-- **Stacks 059E.** Let `M` be the colimit of a directed system of finitely presented modules
`M i`, with transition maps `f i j : M i → M j` and maps `f i : M i → M`. The following are
equivalent:

1. for every map `f : P → M` from a finitely presented module there is a map `g : P → Q` to a
   finitely presented module with `Ker (f ⊗ T) = Ker (g ⊗ T)` for every module `T`;
2. for every `i` there is `j ≥ i` with `Ker (f i ⊗ T) ⊆ Ker (f i j ⊗ T)` for every module `T`;
3. for every `i` there is `j ≥ i` such that `f i j` factors through `f i k` for every `k ≥ i`;
4. the inverse system `Hom (M i, T)` is Mittag-Leffler for every module `T`;
5. the inverse system `Hom (M i, ∏ M s)` is Mittag-Leffler. -/
@[stacks 059E]
theorem _root_.CategoryTheory.Functor.tfae_isMittagLefflerSystem {R : Type u} [CommRing R]
    [Small.{w} R] {J : Type w}
    [Preorder J] [IsDirectedOrder J] [Nonempty J] (F : J ⥤ ModuleCat.{w} R)
    [∀ i, Module.FinitePresentation R (F.obj i)] {c : Cocone F} (hc : IsColimit c) :
    List.TFAE
      [∀ (P : ModuleCat.{w} R) [Module.FinitePresentation R P] (f : P ⟶ c.pt),
          ∃ (Q : ModuleCat.{w} R) (_ : Module.FinitePresentation R Q) (g : P ⟶ Q),
            ∀ T : ModuleCat.{w} R,
              LinearMap.ker (f.hom.rTensor T) = LinearMap.ker (g.hom.rTensor T),
        ∀ i : J, ∃ (j : J) (u : i ⟶ j), ∀ T : ModuleCat.{w} R,
          LinearMap.ker ((c.ι.app i).hom.rTensor T) ≤ LinearMap.ker ((F.map u).hom.rTensor T),
        ∀ i : J, ∃ (j : J) (u : i ⟶ j), ∀ (k : J) (v : i ⟶ k),
          ∃ h : F.obj k ⟶ F.obj j, F.map u = F.map v ≫ h,
        F.IsMittagLefflerSystem,
        (F.op ⋙ yoneda.obj (ModuleCat.of R (∀ s : J, F.obj s))).IsMittagLeffler] := by
  classical
  tfae_have 1 → 2 := by
    intro h1 i
    obtain ⟨Q, _, g, hg⟩ := h1 (F.obj i) (c.ι.app i)
    obtain ⟨k, hk⟩ := exists_eq_comp_of_forall_ker_rTensor_le g (c.ι.app i) fun T ↦ (hg T).ge
    obtain ⟨l, u, h, hh⟩ := exists_map_eq_comp hc hk
    exact ⟨l, u, fun T ↦ (hg T).le.trans (ker_rTensor_le_of_eq_comp hh T)⟩
  tfae_have 2 → 1 := by
    intro h2 P _ f
    obtain ⟨i, g, hg⟩ := exists_comp_eq_of_finitePresentation hc P f
    obtain ⟨j, u, hu⟩ := h2 i
    refine ⟨F.obj j, inferInstance, g ≫ F.map u, fun T ↦ le_antisymm ?_ ?_⟩
    · exact hg ▸ ker_rTensor_comp_le_of_ker_rTensor_le g T (hu T)
    · exact ker_rTensor_le_of_eq_comp (by rw [Category.assoc, c.w, hg]) T
  tfae_have 2 → 3 := by
    intro h2 i
    obtain ⟨j, u, hu⟩ := h2 i
    exact ⟨j, u, fun k v ↦ exists_eq_comp_of_forall_ker_rTensor_le (F.map v) (F.map u)
      fun T ↦ (ker_rTensor_le_of_eq_comp (c.w v).symm T).trans (hu T)⟩
  tfae_have 3 → 2 := by
    intro h3 i
    obtain ⟨j, u, hu⟩ := h3 i
    refine ⟨j, u, fun T x hx ↦ ?_⟩
    obtain ⟨k, v, hv⟩ := exists_map_rTensor_eq_zero hc T i x (LinearMap.mem_ker.1 hx)
    obtain ⟨h, hh⟩ := hu k v
    simp only [LinearMap.mem_ker, hh, ModuleCat.hom_comp, LinearMap.rTensor_comp,
      LinearMap.coe_comp, Function.comp_apply, hv, map_zero]
  exact _root_.CategoryTheory.Functor.tfae_isMittagLefflerSystem_aux tfae_1_to_2 tfae_2_to_1
      tfae_2_to_3 tfae_3_to_2

end DCAG.MittagLeffler.SystemCriterion

open CategoryTheory Limits

namespace DCAG.MittagLeffler.FiniteFreeTest

open scoped TensorProduct

variable {R : Type u} [CommRing R]

/-- `Equidominant f g` says that the maps `f` and `g` out of a common module dominate each other
(059B): `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every test module `N`. Condition 059E (1) asks that
every `f` out of a finitely presented module be `Equidominant` to some `g` into one. -/
private abbrev Equidominant {F M Q : Type v} [AddCommGroup F] [Module R F] [AddCommGroup M]
    [Module R M] [AddCommGroup Q] [Module R Q] (f : F →ₗ[R] M) (g : F →ₗ[R] Q) : Prop :=
  ∀ (N : Type v) [AddCommGroup N] [Module R N],
    LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)

/-- If `Ker (f ⊗ N) ⊆ Ker (g ⊗ N)` for a module `N ≃ R`, then `Ker f ⊆ Ker g`. -/
private theorem ker_le_of_ker_rTensor_le {X Y Z : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] {p : X →ₗ[R] Y} {q : X →ₗ[R] Z}
    (S : Type*) [AddCommGroup S] [Module R S] (eS : S ≃ₗ[R] R)
    (h : LinearMap.ker (p.rTensor S) ≤ LinearMap.ker (q.rTensor S)) :
    LinearMap.ker p ≤ LinearMap.ker q := by
  intro x hx
  have h1 : x ⊗ₜ[R] eS.symm 1 ∈ LinearMap.ker (p.rTensor S) := by
    simp [LinearMap.mem_ker.mp hx]
  simpa using congrArg ((LinearEquiv.lTensor Z eS).trans (TensorProduct.rid R Z))
    (LinearMap.mem_ker.mp (h h1))

/-- For a surjection `π` the kernels of `(f ∘ π) ⊗ N` and `(g ∘ π) ⊗ N` agree if and only if those
of `f ⊗ N` and `g ⊗ N` do. -/
private theorem ker_rTensor_comp_eq_iff_of_surjective {X P Y Z : Type*} [AddCommGroup X]
    [Module R X] [AddCommGroup P] [Module R P] [AddCommGroup Y] [Module R Y] [AddCommGroup Z]
    [Module R Z] {π : X →ₗ[R] P} (hπ : Function.Surjective π) (p : P →ₗ[R] Y) (q : P →ₗ[R] Z)
    (N : Type*) [AddCommGroup N] [Module R N] :
    LinearMap.ker ((p ∘ₗ π).rTensor N) = LinearMap.ker ((q ∘ₗ π).rTensor N) ↔
      LinearMap.ker (p.rTensor N) = LinearMap.ker (q.rTensor N) := by
  rw [LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.ker_comp, LinearMap.ker_comp]
  exact (Submodule.comap_injective_of_surjective (LinearMap.rTensor_surjective N hπ)).eq_iff

/-- Let `π : F → P` be surjective. If `g' : F → Q` and `f ∘ π` dominate each other, then
`g' = g ∘ π` for a map `g` such that `f` and `g` dominate each other. -/
private theorem exists_equidominant_of_surjective [Small.{v} R] {F P M Q : Type v} [AddCommGroup F]
    [Module R F] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup Q]
    [Module R Q] {π : F →ₗ[R] P} (hπ : Function.Surjective π) {f : P →ₗ[R] M} {g' : F →ₗ[R] Q}
    (hg' : Equidominant (f ∘ₗ π) g') : ∃ g : P →ₗ[R] Q, Equidominant f g := by
  obtain ⟨g, hg⟩ := LinearMap.exists_comp_eq_of_ker_le hπ <|
    (LinearMap.ker_le_ker_comp π f).trans <|
    ker_le_of_ker_rTensor_le (Shrink.{v} R) (Shrink.linearEquiv R R) (hg' (Shrink.{v} R)).le
  exact ⟨g, fun N _ _ ↦ (ker_rTensor_comp_eq_iff_of_surjective hπ f g N).mp (hg ▸ hg' N)⟩

/-- **Stacks 05CP.** A module `M` is Mittag-Leffler if and only if for every map `f : F → M` from a
finite free module there is a map `g : F → Q` to a finitely presented module with
`Ker (f ⊗ N) = Ker (g ⊗ N)` for every module `N`. -/
@[stacks 05CP]
theorem _root_.Module.mittagLeffler_iff_forall_finite_free {R : Type u} [CommRing R]
    [Small.{v} R]
    {M : Type v} [AddCommGroup M] [Module R M] :
    (∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
        (f : P →ₗ[R] M), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
          (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
            [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) ↔
      ∀ (F : Type v) [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
        (f : F →ₗ[R] M), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
          (_ : Module.FinitePresentation R Q) (g : F →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
            [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N) := by
  refine ⟨fun h F _ _ _ _ f ↦ ?_, fun h P _ _ _ f ↦ ?_⟩
  · -- A finite free module is finitely presented, so this direction is a weakening.
    have : Module.FinitePresentation R F := Module.finitePresentation_of_projective R F
    exact h F f
  · -- Apply the hypothesis to `f ∘ π` for a surjection `π` onto `P` from a finite free module in
    -- `Type v`, and descend the resulting mutual domination along `π`.
    obtain ⟨n, F, _, _, bF, π, hπ⟩ :=
      DCAG.MittagLeffler.TensorProductStable.exists_finite_free_surjective (R := R) P
    have := Module.Free.of_basis bF
    have := Module.Finite.of_basis bF
    obtain ⟨Q, _, _, _, g', hg'⟩ := h F (f ∘ₗ π)
    obtain ⟨g, hg⟩ := exists_equidominant_of_surjective hπ hg'
    exact ⟨Q, inferInstance, inferInstance, inferInstance, g, hg⟩

end DCAG.MittagLeffler.FiniteFreeTest

/-! ### A presenting system of finitely presented modules

Every module is the colimit of a directed system of finitely presented modules: index the system
by a finite subset `T` of `M` together with a finite set of candidate relations, take `R^T` modulo
those of the candidates that lie in `R^T` and are killed by the canonical surjection, and map the
result to `M`. The construction is shared by the flat-descent and the
flat-plus-countably-generated-implies-projective arguments. -/

namespace DCAG.MittagLeffler.PresentingSystem

section System

variable (R : Type u) [CommRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The canonical surjection onto `M` from the free `R`-module on the underlying set of `M`, with
scalars transported into the universe of `M`. -/
noncomputable def freeProj : (M →₀ Shrink.{v} R) →ₗ[R] M :=
  Finsupp.lsum R fun x ↦ LinearMap.toSpanSingleton R M x ∘ₗ (Shrink.linearEquiv R R).toLinearMap

/-- The surjection `freeProj` on a generator: a single basis element maps to its own scalar
multiple. -/
theorem freeProj_single (x : M) (r : Shrink.{v} R) :
    freeProj R M (Finsupp.single x r) = Shrink.linearEquiv R R r • x := by
  simp [freeProj, LinearMap.toSpanSingleton_apply]

/-- The free direct summand of `M →₀ Shrink R` supported on a finite subset `T` of `M`. -/
noncomputable abbrev freePart (T : Finset M) : Submodule R (M →₀ Shrink.{v} R) :=
  Finsupp.supported (Shrink.{v} R) R (↑T : Set M)

/-- The index set of the presenting system of `M`: a finite subset `T` of `M`, giving the free
part `R^T`, together with a finite set of elements of `M →₀ Shrink R` whose members lying in
`R^T ∩ Ker p` are the relations imposed. -/
abbrev Idx : Type v := Finset M × Finset (M →₀ Shrink.{v} R)

/-- The submodule of relations at an index: the span of those members of the chosen finite set
which lie in the free part and are killed by `freeProj`. -/
noncomputable abbrev rels (i : Idx R M) : Submodule R (freePart R M i.1) :=
  Submodule.span R
    {y | (y : M →₀ Shrink.{v} R) ∈ i.2 ∧ freeProj R M (y : M →₀ Shrink.{v} R) = 0}

/-- The members of the presenting system: `R^T` modulo the finitely many chosen relations. -/
noncomputable abbrev sys (i : Idx R M) : Type v := (freePart R M i.1) ⧸ rels R M i

/-- Enlarging the index carries the relations into the relations. -/
theorem rels_le {i j : Idx R M} (h : i ≤ j) :
    rels R M i ≤ (rels R M j).comap
      (Submodule.inclusion (Finsupp.supported_mono (Finset.coe_subset.2 h.1))) := by
  refine Submodule.span_le.2 ?_
  rintro y ⟨hy1, hy2⟩
  exact Submodule.subset_span ⟨h.2 hy1, hy2⟩

/-- The transition maps of the presenting system. -/
noncomputable def trans (i j : Idx R M) (h : i ≤ j) : sys R M i →ₗ[R] sys R M j :=
  Submodule.mapQ _ _ (Submodule.inclusion (Finsupp.supported_mono (Finset.coe_subset.2 h.1)))
    (rels_le R M h)

/-- The transition map on a class: it is induced by the inclusion of the free parts. -/
theorem trans_mk (i j : Idx R M) (h : i ≤ j) (y : freePart R M i.1) :
    trans R M i j h (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (Submodule.inclusion
        (Finsupp.supported_mono (Finset.coe_subset.2 h.1)) y) := rfl

/-- The canonical maps from the members of the presenting system to `M`. -/
noncomputable def toM (i : Idx R M) : sys R M i →ₗ[R] M :=
  Submodule.liftQ _ (freeProj R M ∘ₗ (freePart R M i.1).subtype) (by
    refine Submodule.span_le.2 ?_
    rintro y ⟨-, hy⟩
    simpa using hy)

/-- The map to `M` on a class: it is `freeProj` on a representative. -/
theorem toM_mk (i : Idx R M) (y : freePart R M i.1) :
    toM R M i (Submodule.Quotient.mk y) = freeProj R M (y : M →₀ Shrink.{v} R) := rfl

/-- The maps to `M` are compatible with the transition maps. -/
theorem toM_trans (i j : Idx R M) (h : i ≤ j) (x : sys R M i) :
    toM R M j (trans R M i j h x) = toM R M i x := by
  obtain ⟨y, rfl⟩ := (rels R M i).mkQ_surjective x
  rfl

omit [AddCommGroup M] [Module R M] in
/-- The free part at a finite subset is finitely presented. -/
theorem finitePresentation_freePart (T : Finset M) :
    Module.FinitePresentation R (freePart R M T) := by
  have hfin : Module.Finite R ((↑T : Set M) →₀ Shrink.{v} R) :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite R (Shrink.{v} R) (↑T : Set M)).symm
  have : Module.FinitePresentation R ((↑T : Set M) →₀ Shrink.{v} R) :=
    Module.finitePresentation_of_projective _ _
  exact Module.FinitePresentation.of_equiv (Finsupp.supportedEquivFinsupp _).symm

end System

end DCAG.MittagLeffler.PresentingSystem
