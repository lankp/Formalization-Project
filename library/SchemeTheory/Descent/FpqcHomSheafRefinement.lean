/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcHomSheafRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcHomSheafAssembly
public import SchemeTheory.Descent.MorphismProperty.StandardFpqcRefinement

/-!
# Fpqc descent of morphisms of quasi-coherent modules

Let $M$ and $N$ be quasi-coherent modules on a scheme $S$. For every fpqc covering of $S$, morphisms
$M \to N$ correspond to morphisms of the associated descent data. Equivalently,
$T \mapsto \operatorname{Hom}(M_T, N_T)$ is an fpqc sheaf on the schemes over $S$.

## Main results

* `AlgebraicGeometry.isSeparatedFor_presheafHom_fpqc`: the presheaf is separated for fpqc coverings.
* `AlgebraicGeometry.isSheafFor_presheafHom_fpqc`: the sheaf condition for an fpqc covering.
* `AlgebraicGeometry.isSheaf_presheafHom`: the presheaf of morphisms is an fpqc sheaf.
* `AlgebraicGeometry.quasiCoherentPresheaf_isSheaf_fpqc`: $T \mapsto \Gamma(T, M_T)$ is an fpqc
  sheaf.

## References

* [Stacks Project, Tag 022E](https://stacks.math.columbia.edu/tag/022E)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- The presieve on the terminal object of the schemes over `X` defined by a family of morphisms
`u i : U i ⟶ X`. -/
abbrev overPresieve {X : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}} (u : ∀ i, U i ⟶ X) :
    Presieve (Over.mk (𝟙 X)) :=
  Presieve.ofArrows (fun i ↦ Over.mk (u i))
    (fun i ↦ (Over.homMk (u i) : Over.mk (u i) ⟶ Over.mk (𝟙 X)))

/-- The presieve on a scheme `Y` over `S` defined by a family of morphisms `u i : U i ⟶ Y.left`. -/
abbrev overPresieveOn (Y : Over S) {ι : Type*} {U : ι → Scheme.{u}} (u : ∀ i, U i ⟶ Y.left) :
    Presieve Y :=
  Presieve.ofArrows (fun i ↦ Over.mk (u i ≫ Y.hom)) (fun i ↦ (Over.homMk (u i) : _ ⟶ Y))

/-- The affine opens of `X`, as morphisms `Spec Γ(V, ⊤) ⟶ X`, form a Zariski covering. -/
lemma ofArrows_affineOpens_mem_zariskiPrecoverage (X : Scheme.{u}) :
    Presieve.ofArrows (fun V : X.affineOpens ↦ Spec Γ(V.1.toScheme, ⊤))
      (fun V ↦ V.1.toScheme.isoSpec.inv ≫ V.1.ι) ∈ Scheme.zariskiPrecoverage.{u} X := by
  rw [Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun x ↦ ?_, fun V ↦ inferInstance⟩
  have hx : x ∈ (⊤ : X.Opens) := trivial
  rw [← iSup_affineOpens_eq_top X] at hx
  obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨y, hy⟩ : x ∈ Set.range V.1.ι.base := by rw [V.1.range_ι]; exact hV
  refine ⟨V, V.1.toScheme.isoSpec.hom.base y, ?_⟩
  simpa [Scheme.Hom.comp_apply] using hy

/-- The open immersion of the spectrum of the `k`-th factor into the spectrum of a finite product of
rings. -/
noncomputable abbrev specPiEval {n : ℕ} (B : Fin n → CommRingCat.{u}) (k : Fin n) :
    Spec (B k) ⟶ Spec (CommRingCat.of (∀ j : Fin n, (B j : Type u))) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j : Fin n ↦ (B j : Type u)) k))

/-- The spectra of the factors form a Zariski covering of the spectrum of a finite product of
rings. -/
lemma ofArrows_specPiEval_mem_zariskiPrecoverage {n : ℕ} (B : Fin n → CommRingCat.{u}) :
    Presieve.ofArrows (fun k ↦ Spec (B k)) (specPiEval B) ∈
      Scheme.zariskiPrecoverage.{u} (Spec (CommRingCat.of (∀ k : Fin n, (B k : Type u)))) := by
  rw [Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun p ↦ ?_, fun k ↦ inferInstance⟩
  obtain ⟨k, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
    (R := fun k : Fin n ↦ (B k : Type u)) p
  exact ⟨k, q, by rw [specPiEval, Spec.map_base]; exact hq⟩

/-- The map from the global functions of `W` to the product of the global functions of a finite
family of affine schemes over `W`. -/
@[sga "3 VIB 11.9.1"]
noncomputable abbrev piAppTopHom {W : Scheme.{u}} {n : ℕ} {A : Fin n → CommRingCat.{u}}
    (g : ∀ k, Spec (A k) ⟶ W) :
    Γ(W, ⊤) ⟶ CommRingCat.of (∀ k : Fin n, (Γ(Spec (A k), ⊤) : Type u)) :=
  CommRingCat.ofHom (RingHom.pi fun k ↦ (g k).appTop.hom)

/-- For `W` affine, the morphism `g k` factors through the spectrum of the product of the global
functions. -/
@[reassoc]
lemma specPiEval_comp_specMap_piAppTopHom {n : ℕ} {W : Scheme.{u}} [IsAffine W]
    {A : Fin n → CommRingCat.{u}} (g : ∀ k, Spec (A k) ⟶ W) (k : Fin n) :
    specPiEval (fun j ↦ Γ(Spec (A j), ⊤)) k ≫ Spec.map (piAppTopHom g) ≫ W.isoSpec.inv =
      (Spec (A k)).isoSpec.inv ≫ g k := by
  rw [← Category.assoc, specPiEval, ← Spec.map_comp]
  have h : piAppTopHom g ≫
      CommRingCat.ofHom (Pi.evalRingHom (fun j : Fin n ↦ (Γ(Spec (A j), ⊤) : Type u)) k) =
      (g k).appTop := by
    ext x
    rfl
  rw [h, Scheme.isoSpec_inv_naturality]

/-- Let `φ` be a faithfully flat map from `R₀` to a finite product of rings, `a : Spec R₀ ⟶ S` a
morphism, and `M` and `N` quasi-coherent modules on `S`. The presheaf of morphisms is separated for
the family of the spectra of the factors over `a`. -/
theorem isSeparatedFor_presheafHom_standardAffine_over {R₀ : CommRingCat.{u}} {n : ℕ}
    {B : Fin n → CommRingCat.{u}} (φ : R₀ ⟶ CommRingCat.of (∀ k : Fin n, (B k : Type u)))
    (hφ : φ.hom.FaithfullyFlat) (a : Spec R₀ ⟶ S) (M N : S.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Presieve.IsSeparatedFor (modulePullbackPseudofunctor.presheafHom M N)
      (overPresieveOn (Over.mk a) (fun k ↦ specPiEval B k ≫ Spec.map φ)) := by
  refine Presieve.isSeparatedFor_of_factorsThru
    (isSheafFor_presheafHom_specMap_over φ hφ a M N).isSeparatedFor ?_
  rintro _ _ ⟨j⟩
  refine ⟨overPresieveOn (Over.mk (Spec.map φ ≫ a)) (specPiEval B),
    (isSheafFor_presheafHom_zariski_over M N (Over.mk (Spec.map φ ≫ a)) (specPiEval B)
      (ofArrows_specPiEval_mem_zariskiPrecoverage B)).isSeparatedFor, ?_⟩
  rintro _ _ ⟨k⟩
  refine ⟨_, ?_, _, Presieve.ofArrows.mk k, ?_⟩
  · exact Over.homMk (𝟙 _) (by simp)
  · apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left]
    simp

/-- For quasi-coherent modules `M` and `N` on `S` and a scheme `T` over `S`, the presheaf of
morphisms is separated for every fpqc covering family of `T`. -/
theorem isSeparatedFor_presheafHom_fpqc (M N : S.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] (T : Over S) {ι : Type*} {U : ι → Scheme.{u}}
    (u : ∀ i, U i ⟶ T.left)
    (hu : Presieve.ofArrows U u ∈ Scheme.fpqcPrecoverage.{u} T.left) :
    Presieve.IsSeparatedFor (modulePullbackPseudofunctor.presheafHom M N)
      (overPresieveOn T u) := by
  refine Presieve.isSeparatedFor_of_factorsThru
    (isSheafFor_presheafHom_zariski_over M N T _
      (ofArrows_affineOpens_mem_zariskiPrecoverage T.left)).isSeparatedFor ?_
  rintro Q q ⟨V⟩
  obtain ⟨n, A, g, a, t, hflat, hcov, hopen, hcomm, hff⟩ :=
    exists_standardFpqcCovering_over_affineOpen ⟨ι, U, u⟩ hu V
  have key := isSeparatedFor_presheafHom_standardAffine_over
    (B := fun j ↦ Γ(Spec (A j), ⊤)) (piAppTopHom g) hff
    ((V.1.toScheme.isoSpec.inv ≫ V.1.ι) ≫ T.hom) M N
  refine ⟨_, key, ?_⟩
  rintro _ _ ⟨k⟩
  refine ⟨_, ?_, _, Presieve.ofArrows.mk (a k), ?_⟩
  · refine Over.homMk ((Spec (A k)).isoSpec.inv ≫ t k) ?_
    simp only [Over.mk_hom, Category.assoc, specPiEval_comp_specMap_piAppTopHom_assoc]
    rw [← Category.assoc (g k) V.1.ι T.hom, ← hcomm k]
    simp
  · apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left]
    simp only [Over.homMk_left, Category.assoc, specPiEval_comp_specMap_piAppTopHom_assoc]
    rw [← hcomm k]

open Limits in
/-- The separated refinement the bind criterion asks for, by fpqc base change.  Let `R` be a
presieve on `T` refined by an fpqc covering family of `T.left`.  Then over every object `Q` of
the schemes over `S` mapping to `T` there is a presieve for which the presheaf of morphisms is
separated and which factors through `R` along the map. -/
theorem exists_isSeparatedFor_factorsThruAlong_fpqc (M N : S.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] {T : Over S} (R : Presieve T) {ι : Type*}
    {U : ι → Scheme.{u}} (w : ∀ i, U i ⟶ T.left)
    (hw : Presieve.ofArrows U w ∈ Scheme.fpqcPrecoverage.{u} T.left)
    (hfac : (overPresieveOn T w).FactorsThru R) {Q : Over S} (c : Q ⟶ T) :
    ∃ R' : Presieve Q,
      Presieve.IsSeparatedFor (modulePullbackPseudofunctor.presheafHom M N) R' ∧
        R'.FactorsThruAlong R c := by
  have hbc : Presieve.ofArrows (fun i ↦ pullback (w i) c.left)
      (fun i ↦ pullback.snd (w i) c.left) ∈ Scheme.fpqcPrecoverage.{u} Q.left :=
    Precoverage.mem_coverings_of_isPullback w hw c.left _
      (fun i ↦ pullback.fst (w i) c.left)
      (fun i ↦ (IsPullback.of_hasPullback (w i) c.left).flip)
  refine ⟨overPresieveOn Q (fun i ↦ pullback.snd (w i) c.left),
    isSeparatedFor_presheafHom_fpqc M N Q _ hbc, ?_⟩
  rintro _ _ ⟨i⟩
  obtain ⟨W, i', e, he, hcomm⟩ := hfac (Presieve.ofArrows.mk (ι := ι) i)
  have hsq : pullback.fst (w i) c.left ≫ w i ≫ T.hom =
      pullback.snd (w i) c.left ≫ Q.hom := by
    rw [← Category.assoc, pullback.condition, Category.assoc, Over.w c]
  refine ⟨W, (Over.homMk (pullback.fst (w i) c.left) hsq :
    Over.mk (pullback.snd (w i) c.left ≫ Q.hom) ⟶ Over.mk (w i ≫ T.hom)) ≫ i', e, he, ?_⟩
  have h2 : i'.left ≫ e.left = w i := by rw [← Over.comp_left, hcomm]; rfl
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.homMk_left, Category.assoc, h2]
  exact pullback.condition

/-- For a faithfully flat map from `R₀` to a finite product of rings, the spectra of the factors
form an fpqc covering of `Spec R₀`. -/
lemma ofArrows_standardAffine_mem_fpqcPrecoverage {R₀ : CommRingCat.{u}} {n : ℕ}
    (B : Fin n → CommRingCat.{u}) (φ : R₀ ⟶ CommRingCat.of (∀ k : Fin n, (B k : Type u)))
    (hφ : φ.hom.FaithfullyFlat) :
    Presieve.ofArrows (fun p : Σ _ : PUnit.{1}, Fin n ↦ Spec (B p.2))
      (fun p ↦ specPiEval B p.2 ≫ Spec.map φ) ∈ Scheme.fpqcPrecoverage.{u} (Spec R₀) := by
  obtain ⟨hflat, hsurj⟩ := (flat_and_surjective_SpecMap_iff φ).mpr hφ
  have hqc : QuasiCompact (Spec.map φ) := quasiCompact_of_compactSpace _
  have hf : Presieve.ofArrows
      (fun _ : PUnit.{1} ↦ Spec (CommRingCat.of (∀ k : Fin n, (B k : Type u))))
      (fun _ ↦ Spec.map φ) ∈ Scheme.fpqcPrecoverage.{u} (Spec R₀) := by
    rw [Presieve.ofArrows_pUnit]
    exact Scheme.Hom.singleton_mem_propQCPrecoverage (P := @Flat.{u}) hflat
  exact Precoverage.comp_mem_coverings _ hf (fun _ k ↦ specPiEval B k)
    (fun _ ↦ Scheme.zariskiPrecoverage_le_fpqcPrecoverage _
      (ofArrows_specPiEval_mem_zariskiPrecoverage B))

/-- For ring maps `φ : R₀ → ∏ k, B k` and `a : T ⟶ S` with `T = Spec R₀`, the presieve on `T` over
`S` of the composites `Spec (B k) ⟶ Spec (∏ k, B k) ⟶ T`. -/
private abbrev standardAffinePresieve {R₀ : CommRingCat.{u}} {n : ℕ}
    (B : Fin n → CommRingCat.{u}) (φ : R₀ ⟶ CommRingCat.of (∀ k : Fin n, (B k : Type u)))
    (a : Spec R₀ ⟶ S) : Presieve (Over.mk a) :=
  Presieve.bindArrows
    (fun _ : PUnit.{1} ↦ (Over.homMk (Spec.map φ) :
        Over.mk (Spec.map φ ≫ (Over.mk a).hom) ⟶ Over.mk a))
    (fun _ ↦ overPresieveOn (Over.mk (Spec.map φ ≫ (Over.mk a).hom)) (specPiEval B))

/-- The composites `Spec (B k) ⟶ T` belong to `standardAffinePresieve`. -/
private theorem factorsThru_standardAffinePresieve {R₀ : CommRingCat.{u}} {n : ℕ}
    (B : Fin n → CommRingCat.{u}) (φ : R₀ ⟶ CommRingCat.of (∀ k : Fin n, (B k : Type u)))
    (a : Spec R₀ ⟶ S) :
    (overPresieveOn (Over.mk a)
      (fun p : Σ _ : PUnit.{1}, Fin n ↦ specPiEval B p.2 ≫ Spec.map φ)).FactorsThru
      (standardAffinePresieve B φ a) := by
  rintro _ _ ⟨p⟩
  refine ⟨_, Over.homMk (𝟙 _) (by simp), _,
    Presieve.bindArrows_comp PUnit.unit (Presieve.ofArrows.mk p.2), ?_⟩
  exact Over.OverMorphism.ext (Category.id_comp _)

/-- Let `φ` be a faithfully flat map from `R₀` to a finite product of rings, `a : Spec R₀ ⟶ S` a
morphism, and `M` and `N` quasi-coherent modules on `S`. The presheaf of morphisms satisfies the
sheaf condition for the family of the spectra of the factors over `a`. -/
private theorem isSheafFor_presheafHom_standardAffine_over {R₀ : CommRingCat.{u}} {n : ℕ}
    (B : Fin n → CommRingCat.{u}) (φ : R₀ ⟶ CommRingCat.of (∀ k : Fin n, (B k : Type u)))
    (hφ : φ.hom.FaithfullyFlat) (a : Spec R₀ ⟶ S) (M N : S.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom M N)
      (standardAffinePresieve B φ a) := by
  refine Presieve.isSheafFor_of_bindArrows _ _ _
    (isSheafFor_presheafHom_specMap_over φ hφ a M N)
    (fun _ ↦ isSheafFor_presheafHom_zariski_over M N
      (Over.mk (Spec.map φ ≫ (Over.mk a).hom)) (specPiEval B)
      (ofArrows_specPiEval_mem_zariskiPrecoverage B))
    le_rfl ?_ ?_
  · intro _ Q c
    exact exists_isSeparatedFor_factorsThruAlong_fpqc M N
      (overPresieveOn (Over.mk (Spec.map φ ≫ (Over.mk a).hom)) (specPiEval B))
      (specPiEval B) (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _
        (ofArrows_specPiEval_mem_zariskiPrecoverage B))
      (Presieve.factorsThru_of_le _ _ le_rfl) c
  · exact fun Q h hh ↦ ⟨⊤, Presieve.isSeparatedFor_top _, fun Z g _ ↦ ⟨Q, g, h, hh, rfl⟩⟩

/-- For an fpqc covering family `f i : X i ⟶ S` and quasi-coherent modules `M` and `N` on `S`, the
presheaf of morphisms satisfies the sheaf condition for the family. -/
theorem isSheafFor_presheafHom_fpqc (M N : S.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] {ι : Type*} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage.{u} S) :
    Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom M N) (overPresieve f) := by
  choose n A g aa t hflat hcov hopen hcomm hff using
    fun V : S.affineOpens ↦ exists_standardFpqcCovering_over_affineOpen
      (⟨ι, X, f⟩ : PreZeroHypercover S) hf V
  let v (V : S.affineOpens) : Spec Γ(V.1.toScheme, ⊤) ⟶ S := V.1.toScheme.isoSpec.inv ≫ V.1.ι
  have hv : Presieve.ofArrows _ v ∈ Scheme.zariskiPrecoverage.{u} S :=
    ofArrows_affineOpens_mem_zariskiPrecoverage S
  let B (V : S.affineOpens) (j : Fin (n V)) : CommRingCat.{u} := Γ(Spec (A V j), ⊤)
  have hB (V : S.affineOpens) := ofArrows_standardAffine_mem_fpqcPrecoverage (B V)
    (piAppTopHom (g V)) (hff V)
  refine (Presieve.isSheafFor_iff_generate (overPresieve f)).mpr
    (Presieve.isSheafFor_of_bindArrows
      (fun V ↦ (Over.homMk (v V) : Over.mk (v V ≫ (Over.mk (𝟙 S)).hom) ⟶ Over.mk (𝟙 S)))
      (fun V ↦ standardAffinePresieve (B V) (piAppTopHom (g V)) (v V ≫ (Over.mk (𝟙 S)).hom)) _
      (isSheafFor_presheafHom_zariski_over M N (Over.mk (𝟙 S)) v hv)
      (fun V ↦ isSheafFor_presheafHom_standardAffine_over (B V) _ (hff V) _ M N) ?_
      (fun V Q c ↦ exists_isSeparatedFor_factorsThruAlong_fpqc M N _ _ (hB V)
        (factorsThru_standardAffinePresieve (B V) _ _) c)
      fun Q h _ ↦ exists_isSeparatedFor_factorsThruAlong_fpqc M N _ _
        (Precoverage.comp_mem_coverings _ (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ hv) _ hB)
        ?_ h)
  · rintro Z q ⟨V, -, ⟨-, -, ⟨k⟩, rfl⟩, rfl⟩
    refine ⟨Over.mk (f (aa V k)), Over.homMk ((Spec (A V k)).isoSpec.inv ≫ t V k) ?_,
      Over.homMk (f (aa V k)), Presieve.ofArrows.mk (aa V k), Over.OverMorphism.ext ?_⟩
    all_goals simp only [Over.mk_hom, Over.comp_left, Over.homMk_left, Category.assoc,
      Category.comp_id, B, v, specPiEval_comp_specMap_piAppTopHom_assoc]
    all_goals rw [← hcomm V k]
  · rintro _ _ ⟨q⟩
    exact ⟨_, Over.homMk (𝟙 _) (by simp), _, Presieve.bindArrows_comp q.1
      (Presieve.bindArrows_comp PUnit.unit (Presieve.ofArrows.mk q.2.2)),
      Over.OverMorphism.ext ((Category.id_comp _).trans (Category.assoc _ _ _).symm)⟩

/-- The sheaf condition of `isSheaf_presheafHom` for the coverings of `S` itself. -/
private theorem isSheafFor_presheafHom_base (R : Presieve S)
    (hR : R ∈ Scheme.fpqcPrecoverage.{u} S)
    (M N : S.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom M N)
      ((Sieve.overEquiv (Over.mk (𝟙 S))).symm (Sieve.generate R)).arrows := by
  obtain ⟨I, X, f, rfl⟩ := R.exists_eq_ofArrows
  have h := isSheafFor_presheafHom_fpqc M N f hR
  rw [Presieve.isSheafFor_iff_generate] at h
  convert h using 2
  exact (OrderIso.symm_apply_eq _).mpr (Sieve.overEquiv_ofArrows
    (fun i ↦ Over.mk (f i)) (fun i ↦ (Over.homMk (f i) : Over.mk (f i) ⟶ Over.mk (𝟙 S)))).symm

/-- The sheaf condition of `isSheaf_presheafHom` for a covering of a scheme `T` over `S`. -/
private theorem isSheafFor_presheafHom (T : Over S) (R : Presieve T.left)
    (hR : R ∈ Scheme.fpqcPrecoverage.{u} T.left)
    (M N : S.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Presieve.IsSheafFor (modulePullbackPseudofunctor.presheafHom M N)
      ((Sieve.overEquiv T).symm (Sieve.generate R)).arrows := by
  obtain ⟨T, a, rfl⟩ := T.mk_surjective
  have h := isSheafFor_presheafHom_base R hR
    ((Scheme.Modules.pullback a).obj M) ((Scheme.Modules.pullback a).obj N)
  change Presieve.IsSheafFor
    (modulePullbackPseudofunctor.presheafHom
      ((modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.obj M)
      ((modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.obj N))
    ((Sieve.overEquiv (Over.mk (𝟙 T))).symm (Sieve.generate R)).arrows at h
  rw [← Presieve.isSheafFor_iff_of_iso
    (modulePullbackPseudofunctor.overMapCompPresheafHomIso M N a),
    Presieve.isSheafFor_over_map_op_comp_iff (X' := Over.mk a)
      (e := Over.isoMk (Iso.refl _))] at h
  convert h using 2
  refine le_antisymm ?_ ?_
  · intro Y f hf
    exact ⟨Over.mk f.left, Over.homMk f.left,
      Over.homMk (𝟙 _) (by simpa using Over.w f), hf, by cat_disch⟩
  · rintro X b ⟨Y, c, d, h, fac⟩
    replace fac := (Over.forget _).congr_map fac
    simp at fac
    change (Sieve.generate R).arrows b.left
    simpa [fac] using (Sieve.generate R).downward_closed h d.left

/-- For quasi-coherent modules `M` and `N` on `S`, the presheaf
$T \mapsto \operatorname{Hom}(M_T, N_T)$ is an fpqc sheaf. -/
theorem isSheaf_presheafHom (M N : S.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Presheaf.IsSheaf (Scheme.fpqcTopology.{u}.over S)
      (modulePullbackPseudofunctor.presheafHom M N) := by
  rw [isSheaf_iff_isSheaf_of_type,
    show Scheme.fpqcTopology.{u} = Scheme.fpqcPrecoverage.{u}.toGrothendieck from rfl,
    over_toGrothendieck_eq_toGrothendieck_comap_forget,
    ← Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck,
    Presieve.isSheaf_pretopology]
  intro T R hR
  simp only [Precoverage.toPretopology_toPrecoverage, Precoverage.mem_comap_iff,
    Over.forget_obj] at hR
  rw [Presieve.isSheafFor_iff_generate]
  have h := isSheafFor_presheafHom T _ hR M N
  convert h using 2
  apply (Sieve.overEquiv T).injective
  simp [Sieve.overEquiv_generate, ← Sieve.arrows_generate_map_eq_functorPushforward]

/-- For a quasi-coherent module `F` on `S`, the presheaf $T \mapsto \Gamma(T, F_T)$ is an fpqc
sheaf. -/
@[stacks 03DT "fpqc covering"]
theorem quasiCoherentPresheaf_isSheaf_fpqc (S : Scheme.{u}) (F : S.Modules)
    [F.IsQuasicoherent] :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (quasiCoherentPresheafFunctor S F) :=
  Presheaf.isSheaf_of_isSheaf_comp (Scheme.fpqcTopology.over S)
    (quasiCoherentPresheafFunctor S F) (CategoryTheory.forget AddCommGrpCat)
    ((Presheaf.isSheaf_of_iso_iff (quasiCoherentPresheafIsoPresheafHom F)).mpr
      (isSheaf_presheafHom (Scheme.unitModule S) F))

end AlgebraicGeometry
