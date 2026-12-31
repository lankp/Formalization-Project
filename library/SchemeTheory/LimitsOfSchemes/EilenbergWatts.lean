/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWatts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Right exact linear endofunctors of modules are tensor products

The Eilenberg–Watts theorem: an additive `R`-linear endofunctor `F` of `ModuleCat R` that preserves
finite colimits and coproducts is `F(R) ⊗[R] -`.

## Main definitions

* `DCAG.EilenbergWatts.map`: the comparison `F(R) ⊗[R] M →ₗ[R] F(M)`.
* `DCAG.EilenbergWatts.iso`: the natural isomorphism.
* `DCAG.ModuleCat.finsuppCofan`: the free module `ι →₀ R` as a coproduct of copies of `R`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category C] {D : Type*} [Category D] {G H : C ⥤ D}

/-- A natural transformation of functors preserving a coproduct is an isomorphism on the coproduct
if it is one on each member of the family. -/
lemma isIso_app_of_isColimit_cofan (τ : G ⟶ H) {ι : Type*} {f : ι → C} (c : Cofan f)
    (hG : IsColimit (G.mapCocone c)) (hH : IsColimit (H.mapCocone c))
    (h : ∀ i, IsIso (τ.app (f i))) : IsIso (τ.app c.pt) := by
  let d : Cocone ((Discrete.functor f) ⋙ H) :=
    { pt := G.obj c.pt
      ι := Discrete.natTrans (fun i ↦ inv (τ.app (f i.as)) ≫ G.map (c.inj i.as)) }
  have hd : ∀ j : ι, d.ι.app ⟨j⟩ = inv (τ.app (f j)) ≫ G.map (c.ι.app ⟨j⟩) := fun _ ↦ rfl
  have key : ∀ j : ι, G.map (c.ι.app ⟨j⟩) ≫ τ.app c.pt = τ.app (f j) ≫ H.map (c.ι.app ⟨j⟩) :=
    fun j ↦ τ.naturality _
  have hfac : ∀ j : ι, H.map (c.ι.app ⟨j⟩) ≫ hH.desc d = d.ι.app ⟨j⟩ := fun j ↦ by
    simpa only [Functor.mapCocone_ι_app] using hH.fac d ⟨j⟩
  refine ⟨hH.desc d, ?_, ?_⟩
  · refine hG.hom_ext (fun ⟨j⟩ ↦ ?_)
    simp only [Functor.mapCocone_ι_app]
    rw [reassoc_of% key j, hfac j, hd j, IsIso.hom_inv_id_assoc]
    simp
  · refine hH.hom_ext (fun ⟨j⟩ ↦ ?_)
    simp only [Functor.mapCocone_ι_app]
    rw [← Category.assoc, hfac j, hd j, Category.assoc, key j, IsIso.inv_hom_id_assoc]
    simp

end CategoryTheory.NatTrans

namespace DCAG

variable {R : Type u} [CommRing R]

namespace ModuleCat

/-- The free module `ι →₀ R`, presented as a coproduct of copies of `R` indexed by `ι`. -/
noncomputable def finsuppCofan (ι : Type u) :
    Cofan (fun _ : ι ↦ ModuleCat.of R R) :=
  Cofan.mk (ModuleCat.of R (ι →₀ R)) (fun i ↦ ModuleCat.ofHom (Finsupp.lsingle i))

/-- The cone point of `finsuppCofan ι` is the free module `ι →₀ R`. -/
@[simp]
lemma finsuppCofan_pt (ι : Type u) :
    (finsuppCofan (R := R) ι).pt = ModuleCat.of R (ι →₀ R) :=
  rfl

/-- The free module `ι →₀ R` is the coproduct of copies of `R` indexed by `ι`. -/
noncomputable def isColimitFinsuppCofan (ι : Type u) : IsColimit (finsuppCofan (R := R) ι) :=
  Cofan.IsColimit.mk _ (fun t ↦ ModuleCat.ofHom (Finsupp.lsum R (fun i ↦ (t.inj i).hom)))
    (by intro t j; ext; simp [finsuppCofan])
    (by
      intro t m hm
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext'
      intro i
      have h : m.hom ∘ₗ (Finsupp.lsingle i : R →ₗ[R] (ι →₀ R)) = (t.inj i).hom := by
        rw [← hm i]; rfl
      refine h.trans ?_
      apply LinearMap.ext
      intro r
      change (t.inj i).hom r = Finsupp.lsum R (fun j ↦ (t.inj j).hom) (Finsupp.single i r)
      simp)

/-- The map from the free module on the elements of a module to it: `Finsupp.single m r ↦ r • m`. -/
noncomputable def freeCover (M : ModuleCat.{u} R) : ModuleCat.of R (↥M →₀ R) ⟶ M :=
  ModuleCat.ofHom (Finsupp.lsum R (fun m ↦ LinearMap.toSpanSingleton R M m))

/-- `freeCover M` sends `Finsupp.single m r` to `r • m`. -/
@[simp]
lemma freeCover_single (M : ModuleCat.{u} R) (m : M) (r : R) :
    (freeCover M).hom (Finsupp.single m r) = r • m := by
  simp [freeCover, LinearMap.toSpanSingleton]

/-- `freeCover M` is surjective. -/
lemma freeCover_surjective (M : ModuleCat.{u} R) : Function.Surjective (freeCover M).hom :=
  fun m ↦ ⟨Finsupp.single m 1, by rw [freeCover_single, one_smul]⟩

/-- `freeCover M` sends `Finsupp.single m 1` to `m`. -/
lemma freeCover_single_one (M : ModuleCat.{u} R) (m : M) :
    (freeCover M).hom (Finsupp.single m 1) = m := by
  rw [freeCover_single, one_smul]

/-- The tautological presentation `freeCover M` is an epimorphism. -/
instance (M : ModuleCat.{u} R) : Epi (freeCover M) :=
  (ModuleCat.epi_iff_surjective _).2 (freeCover_surjective M)

end ModuleCat

namespace EilenbergWatts

/-- A right exact additive functor carries an exact sequence `B ⟶ A ⟶ M ⟶ 0` to an exact
sequence. -/
lemma exact_map_and_epi (G : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [G.Additive]
    [PreservesFiniteColimits G] (S : ShortComplex (ModuleCat.{u} R)) (h : S.Exact)
    (he : Epi S.g) : (S.map G).Exact ∧ Epi (G.map S.g) :=
  (show ∀ T : ShortComplex (ModuleCat.{u} R), T.Exact ∧ Epi T.g →
      (T.map G).Exact ∧ Epi (G.map T.g) from
    ((Functor.preservesFiniteColimits_tfae G).out 4 2).mp
      (inferInstance : PreservesFiniteColimits G)) S ⟨h, he⟩

section Criterion

variable {G H : ModuleCat.{u} R ⥤ ModuleCat.{u} R} [G.Additive] [H.Additive]

/-- A natural transformation between two right exact functors is an isomorphism at `M` if it is one
at the two terms of a presentation `B ⟶ A ⟶ M ⟶ 0`. -/
lemma isIso_app_of_presentation [PreservesFiniteColimits G] [PreservesFiniteColimits H]
    (τ : G ⟶ H) {B A M : ModuleCat.{u} R} (u : B ⟶ A) (π : A ⟶ M)
    (hrange : LinearMap.range u.hom = LinearMap.ker π.hom) [Epi π]
    (hB : IsIso (τ.app B)) (hA : IsIso (τ.app A)) :
    IsIso (τ.app M) := by
  have hS := ShortComplex.Exact.moduleCat_of_range_eq_ker u π hrange
  obtain ⟨hHex, hHepi⟩ := exact_map_and_epi H _ hS ‹Epi π›
  obtain ⟨hGex, hGepi⟩ := exact_map_and_epi G _ hS ‹Epi π›
  rw [ShortComplex.moduleCat_exact_iff] at hHex hGex
  simp only [ShortComplex.map_X₂, ShortComplex.map_f, ShortComplex.map_g,
    ShortComplex.moduleCatMkOfKerLERange_f, ShortComplex.moduleCatMkOfKerLERange_g] at hHex hGex
  have hHsurj : Function.Surjective (H.map π).hom := (ModuleCat.epi_iff_surjective _).1 hHepi
  have hGsurj : Function.Surjective (G.map π).hom := (ModuleCat.epi_iff_surjective _).1 hGepi
  have hnat : ∀ {Z W : ModuleCat.{u} R} (g : Z ⟶ W) (z : G.obj Z),
      (τ.app W).hom ((G.map g).hom z) = (H.map g).hom ((τ.app Z).hom z) := fun g z ↦
    congrArg (fun h : G.obj _ ⟶ H.obj _ ↦ h.hom z) (τ.naturality g)
  have hBbij := (ConcreteCategory.isIso_iff_bijective (τ.app B)).1 hB
  have hAbij := (ConcreteCategory.isIso_iff_bijective (τ.app A)).1 hA
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun z z' hz ↦ ?_, fun y ↦ ?_⟩
  · rw [← sub_eq_zero] at hz ⊢
    rw [← map_sub] at hz
    obtain ⟨w, hw⟩ := hGsurj (z - z')
    rw [← hw, hnat π w] at hz
    obtain ⟨b, hb⟩ := hHex _ hz
    obtain ⟨b', rfl⟩ := hBbij.2 b
    have hb' : (τ.app A).hom ((G.map u).hom b') = (τ.app A).hom w := by
      rw [hnat u b']; exact hb
    rw [← hw, ← hAbij.1 hb', ← ModuleCat.comp_apply, ← G.map_comp,
      show u ≫ π = 0 from (ShortComplex.moduleCatMkOfKerLERange u π hrange.le).zero]
    simp
  · obtain ⟨a, rfl⟩ := hHsurj y
    obtain ⟨a', rfl⟩ := hAbij.2 a
    exact ⟨(G.map π).hom a', hnat π a'⟩

end Criterion

variable (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [Functor.Linear R F]

/-- `F` applied to the multiplication map `r ↦ r • m`, as an `R`-bilinear map in `m` and in the
argument. -/
noncomputable def bil (M : ModuleCat.{u} R) :
    M →ₗ[R] (F.obj (ModuleCat.of R R) →ₗ[R] F.obj M) where
  toFun m := (F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))).hom
  map_add' m m' := by
    have h : (LinearMap.toSpanSingleton R M (m + m')) =
        LinearMap.toSpanSingleton R M m + LinearMap.toSpanSingleton R M m' := by
      ext; simp [LinearMap.toSpanSingleton, smul_add]
    rw [show ModuleCat.ofHom (LinearMap.toSpanSingleton R M (m + m')) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R M m) +
        ModuleCat.ofHom (LinearMap.toSpanSingleton R M m') by rw [h]; rfl]
    simp [F.map_add]
  map_smul' r m := by
    have h : (LinearMap.toSpanSingleton R M (r • m)) =
        (LinearMap.toSpanSingleton R M m) ∘ₗ (r • LinearMap.id) := by
      ext; simp [LinearMap.toSpanSingleton, smul_smul, mul_comm]
    rw [show ModuleCat.ofHom (LinearMap.toSpanSingleton R M (r • m)) =
      (r • (𝟙 (ModuleCat.of R R))) ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R M m) by
        rw [h]; ext; simp [LinearMap.toSpanSingleton]]
    rw [F.map_comp, Functor.Linear.map_smul]
    ext x
    simp

/-- The Eilenberg-Watts comparison map `F(R) ⊗[R] M →ₗ[R] F(M)`. -/
noncomputable def map (M : ModuleCat.{u} R) :
    (F.obj (ModuleCat.of R R)) ⊗[R] M →ₗ[R] F.obj M :=
  TensorProduct.lift (bil F M).flip

/-- The comparison `map F M` sends `x ⊗ m` to `F(r ↦ r • m)` applied to `x`. -/
@[simp]
lemma map_tmul (M : ModuleCat.{u} R) (x : F.obj (ModuleCat.of R R)) (m : M) :
    map F M (x ⊗ₜ m) = (F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))).hom x :=
  rfl

/-- The Eilenberg-Watts comparison, as a natural transformation `F(R) ⊗ - ⟶ F`. -/
noncomputable def trans : tensorLeft (F.obj (ModuleCat.of R R)) ⟶ F where
  app M := ModuleCat.ofHom (map F M)
  naturality M N g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro y m
    change map F N (y ⊗ₜ (g.hom m)) = (F.map g).hom (map F M (y ⊗ₜ m))
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton R N (g.hom m)) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton R M m) ≫ g := by
      ext; simp [LinearMap.toSpanSingleton]
    rw [map_tmul, map_tmul, h, F.map_comp, ModuleCat.comp_apply]

/-- The component of `trans F` at `M` sends `x ⊗ m` to `F(r ↦ r • m)` applied to `x`. -/
@[simp]
lemma trans_app_tmul (M : ModuleCat.{u} R) (x : F.obj (ModuleCat.of R R)) (m : M) :
    ((trans F).app M).hom (x ⊗ₜ m) =
      (F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))).hom x :=
  rfl

/-- At `M = R` the comparison is an isomorphism. -/
instance isIso_trans_app_self : IsIso ((trans F).app (ModuleCat.of R R)) := by
  have h : ((trans F).app (ModuleCat.of R R)).hom =
      (TensorProduct.rid R (F.obj (ModuleCat.of R R))).toLinearMap := by
    apply TensorProduct.ext'
    intro x r
    change (F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R R r))).hom x = _
    rw [show ModuleCat.ofHom (LinearMap.toSpanSingleton R R r) = r • 𝟙 (ModuleCat.of R R) by
      ext; simp [LinearMap.toSpanSingleton, mul_comm]]
    rw [Functor.Linear.map_smul]
    simp
  exact ⟨ModuleCat.ofHom (TensorProduct.rid R (F.obj (ModuleCat.of R R))).symm.toLinearMap,
    ModuleCat.hom_ext (by rw [ModuleCat.hom_comp, h]; ext x; simp),
    ModuleCat.hom_ext (by rw [ModuleCat.hom_comp, h]; ext x; simp)⟩

section

variable [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F]

/-- The comparison is an isomorphism at a free module. -/
instance isIso_trans_app_finsupp (ι : Type u) :
    IsIso ((trans F).app (ModuleCat.of R (ι →₀ R))) := by
  have : PreservesColimitsOfShape (Discrete ι) (tensorLeft (F.obj (ModuleCat.of R R))) :=
    inferInstance
  exact NatTrans.isIso_app_of_isColimit_cofan (trans F) (DCAG.ModuleCat.finsuppCofan ι)
    (isColimitOfPreserves _ (DCAG.ModuleCat.isColimitFinsuppCofan ι))
    (isColimitOfPreserves _ (DCAG.ModuleCat.isColimitFinsuppCofan ι))
    (fun _ ↦ isIso_trans_app_self F)

variable [PreservesFiniteColimits F]

omit [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F] in
/-- The comparison is an isomorphism at `M` if it is one at the two terms of a presentation of
`M`. -/
lemma isIso_trans_app_of_presentation {B A M : ModuleCat.{u} R} (u : B ⟶ A) (π : A ⟶ M)
    (hrange : LinearMap.range u.hom = LinearMap.ker π.hom) [Epi π]
    (hB : IsIso ((trans F).app B)) (hA : IsIso ((trans F).app A)) :
    IsIso ((trans F).app M) :=
  isIso_app_of_presentation (trans F) u π hrange hB hA

/-- The comparison is an isomorphism at every module. -/
instance isIso_trans_app (M : ModuleCat.{u} R) : IsIso ((trans F).app M) := by
  set π := DCAG.ModuleCat.freeCover M with hπ
  set K := LinearMap.ker π.hom with hK
  refine isIso_trans_app_of_presentation F
    (DCAG.ModuleCat.freeCover (ModuleCat.of R ↥K) ≫ ModuleCat.ofHom K.subtype) π ?_
    (isIso_trans_app_finsupp F _) (isIso_trans_app_finsupp F _)
  apply le_antisymm
  · rintro x ⟨b, rfl⟩
    exact ((DCAG.ModuleCat.freeCover (ModuleCat.of R ↥K)).hom b).2
  · intro x hx
    refine ⟨Finsupp.single ⟨x, hx⟩ 1, ?_⟩
    change K.subtype ((DCAG.ModuleCat.freeCover (ModuleCat.of R ↥K)).hom
      (Finsupp.single ⟨x, hx⟩ 1)) = x
    rw [DCAG.ModuleCat.freeCover_single_one]
    simp

/-- The Eilenberg-Watts comparison `trans F` is a natural isomorphism. -/
instance isIso_trans : IsIso (trans F) :=
  NatIso.isIso_of_isIso_app _

/-- A right exact `R`-linear endofunctor `F` of `R`-modules which commutes with direct sums is the
tensor product with `F(R)`. -/
noncomputable def iso : tensorLeft (F.obj (ModuleCat.of R R)) ≅ F :=
  asIso (trans F)

/-- The forward map of `iso F` is the comparison `trans F`. -/
@[simp]
lemma iso_hom : (iso F).hom = trans F := rfl

end

end EilenbergWatts

end DCAG
