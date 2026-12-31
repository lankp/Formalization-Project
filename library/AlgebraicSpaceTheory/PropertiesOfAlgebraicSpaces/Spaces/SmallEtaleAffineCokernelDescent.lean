/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAffineCokernelDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineOverlaps

/-!
# Injectivity of restriction for a cokernel of presheaves of modules

## Main results

* `AlgebraicGeometry.Space.SmallEtale.algebra_isPushout_gamma_of_isPullback`: the ring of a fibre
  product of affine charts is the pushout of their rings.
* `AlgebraicGeometry.Space.SmallEtale.exists_finite_affine_ofArrows_le_over`: every covering sieve
  of an affine chart over `V` contains a finite covering by affine charts.
* `AlgebraicGeometry.Space.SmallEtale.isSeparatedFor_affine_of_injective_map`: a presheaf is
  separated for the coverings of an affine chart if restriction to finite coverings by affine charts
  is injective.
* `AlgebraicGeometry.Space.SmallEtale.isSheafFor_affine_of_isSheafFor_fppf`: the sheaf condition for
  coverings by affine charts follows from that for coverings whose schemes are a flat covering.
* `AlgebraicGeometry.Space.SmallEtale.injective_map_of_isPresheafCokernel_of_fppf`: the restriction
  of the sections of a cokernel of presheaves to a finite flat covering by affine charts is
  injective.
* `AlgebraicGeometry.Space.SmallEtale.injective_map_of_isPresheafCokernel`: the restriction of the
  sections of a cokernel of presheaves to a finite covering by affine charts is injective.
* `AlgebraicGeometry.Space.SmallEtale.injective_map_cokernel_of_isAffineOver`: the statement of
  `injective_map_of_isPresheafCokernel` for the cokernel in presheaves of modules.
* `AlgebraicGeometry.Space.SmallEtale.isSheafFor_cokernel_affine_of_isSheafFor_fppf`: the statement
  of `isSheafFor_affine_of_isSheafFor_fppf` for the cokernel in presheaves of modules.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe z t u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

namespace SmallEtale

/-- The scheme of a chart over `V`. -/
local notation "Sch(" W ")" =>
  Functor.obj (BigFppfOver.toScheme B S hS)
    (Functor.obj (SmallEtale.toOver B S hS F) (Over.left W :))

section Slice

variable (hF : IsAlgebraicSpace B S hS F) {V : (smallEtaleRingedSite B S hS F hF).C}

/-! ### The rings of the overlaps of a covering family as a pushout -/

/-- The ring of a fibre product of affine charts is the pushout of their rings. -/
theorem algebra_isPushout_gamma_of_isPullback {W Y D Pb : Over V}
    {fst : Pb ⟶ Y} {snd : Pb ⟶ D} {f : Y ⟶ W} {g : D ⟶ W} (h : IsPullback fst snd f g)
    (hW : IsAffine Sch(W))
    (hY : IsAffine Sch(Y))
    (hD : IsAffine Sch(D))
    [Algebra Γ(Sch(W), ⊤)
      Γ(Sch(Y), ⊤)]
    [Algebra Γ(Sch(W), ⊤)
      Γ(Sch(D), ⊤)]
    [Algebra Γ(Sch(Y), ⊤)
      Γ(Sch(Pb), ⊤)]
    [Algebra Γ(Sch(D), ⊤)
      Γ(Sch(Pb), ⊤)]
    [Algebra Γ(Sch(W), ⊤)
      Γ(Sch(Pb), ⊤)]
    [IsScalarTower Γ(Sch(W), ⊤)
      Γ(Sch(Y), ⊤)
      Γ(Sch(Pb), ⊤)]
    [IsScalarTower Γ(Sch(W), ⊤)
      Γ(Sch(D), ⊤)
      Γ(Sch(Pb), ⊤)]
    (hf : algebraMap Γ(Sch(W), ⊤)
        Γ(Sch(Y), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map f.left)).appTop.hom)
    (hg : algebraMap Γ(Sch(W), ⊤)
        Γ(Sch(D), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map g.left)).appTop.hom)
    (hfst : algebraMap Γ(Sch(Y), ⊤)
        Γ(Sch(Pb), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map fst.left)).appTop.hom)
    (hsnd : algebraMap Γ(Sch(D), ⊤)
        Γ(Sch(Pb), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map snd.left)).appTop.hom) :
    Algebra.IsPushout Γ(Sch(W), ⊤)
      Γ(Sch(Y), ⊤)
      Γ(Sch(D), ⊤)
      Γ(Sch(Pb), ⊤) :=
  have _ := hW
  have _ := hY
  have _ := hD
  algebra_isPushout_appTop_of_isPullback
    (isPullback_toScheme_of_isPullback B S hS F h) hf hg hfst hsnd

/-! ### Finite affine flat refinements of a covering sieve -/

/-- Every covering sieve of an affine chart over `V` contains a finite covering by affine charts. -/
theorem exists_finite_affine_ofArrows_le_over (Z : Over V)
    (hZ : IsAffine Sch(Z))
    (T : Sieve Z) (hT : T ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z) :
    ∃ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ Z),
      (∀ i, IsAffine Sch(Y i)) ∧ (∀ i, T (g i)) ∧
        Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z ∧
        Presieve.ofArrows
            (fun i ↦ Sch(Y i))
            (fun i ↦ (BigFppfOver.toScheme B S hS).map
              ((SmallEtale.toOver B S hS F).map (g i).left)) ∈
          Scheme.fppfPrecoverage Sch(Z) :=
  exists_finite_affine_etale_ofArrows_le_over B S hS F Z.hom hZ T hT

/-! ### Separatedness and the sheaf condition at the objects with affine underlying scheme -/

/-- A presheaf is separated for the coverings of an affine chart if restriction to finite coverings
by affine charts is injective. -/
theorem isSeparatedFor_affine_of_injective_map (G : (Over V)ᵒᵖ ⥤ Type z)
    (hinj : ∀ Z : Over V, IsAffine Sch(Z) →
      ∀ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ Z),
        (∀ i, IsAffine Sch(Y i)) →
        Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z →
          Function.Injective fun s : G.obj (op Z) ↦ fun i ↦ G.map (g i).op s)
    (Z : Over V) (hZ : IsAffine Sch(Z))
    (T : Sieve Z) (hT : T ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z) :
    Presieve.IsSeparatedFor G (T : Presieve Z) := by
  obtain ⟨k, Y, g, hYaff, hgT, hgcov, -⟩ :=
    exists_finite_affine_ofArrows_le_over B S hS F hF Z hZ T hT
  exact Presheaf.isSeparatedFor_of_exists_isSeparatedFor_le G T g hgT
    (Presieve.isSeparatedFor_ofArrows_of_injective g (hinj Z hZ k Y g hYaff hgcov))

/-- The sheaf condition for coverings by affine charts follows from that for coverings whose schemes
are a flat covering. -/
theorem isSheafFor_affine_of_isSheafFor_fppf (G : (Over V)ᵒᵖ ⥤ Type z)
    (hsep : ∀ Z : Over V, IsAffine Sch(Z) →
      ∀ T : Sieve Z, T ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z →
        Presieve.IsSeparatedFor G (T : Presieve Z))
    (W : Over V) (hW : IsAffine Sch(W))
    (hfppf : ∀ (k : ℕ) (Y' : Fin k → Over V) (g' : ∀ j, Y' j ⟶ W),
      (∀ j, IsAffine Sch(Y' j)) →
      Sieve.ofArrows Y' g' ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) W →
      Presieve.ofArrows
          (fun j ↦ Sch(Y' j))
          (fun j ↦ (BigFppfOver.toScheme B S hS).map
            ((SmallEtale.toOver B S hS F).map (g' j).left)) ∈
        Scheme.fppfPrecoverage Sch(W) →
        Presieve.IsSheafFor G (Presieve.ofArrows Y' g'))
    {ιi : Type*} (Y : ιi → Over V) (g : ∀ i, Y i ⟶ W)
    (hY : ∀ i, IsAffine Sch(Y i))
    (hcov : Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) W) :
    Presieve.IsSheafFor G (Presieve.ofArrows Y g) := by
  have mc : ∀ {U U' U'' : Over V} (α : U ⟶ U') (β : U' ⟶ U'') (t : G.obj (op U'')),
      G.map α.op (G.map β.op t) = G.map (α ≫ β).op t := fun α β t ↦
    (Functor.map_comp_apply G β.op α.op t).symm
  obtain ⟨k, Y', g', hY'aff, hmem, hcov', hfp⟩ :=
    exists_finite_affine_ofArrows_le_over B S hS F hF W hW (Sieve.ofArrows Y g) hcov
  choose σ hh hfac using fun j ↦ (Sieve.mem_ofArrows_iff _ _ _).1 (hmem j)
  rw [Presieve.isSheafFor_arrows_iff]
  intro s hs
  have hs' : Presieve.Arrows.Compatible G g' fun j ↦ G.map (hh j).op (s (σ j)) := by
    intro j₁ j₂ Z₀ k₁ k₂ hk
    have hcc : (k₁ ≫ hh j₁) ≫ g (σ j₁) = (k₂ ≫ hh j₂) ≫ g (σ j₂) := by
      rw [Category.assoc, Category.assoc, ← hfac j₁, ← hfac j₂]; exact hk
    rw [mc k₁ (hh j₁), mc k₂ (hh j₂)]
    exact hs (σ j₁) (σ j₂) Z₀ (k₁ ≫ hh j₁) (k₂ ≫ hh j₂) hcc
  obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff ..).1
    (hfppf k Y' g' hY'aff hcov' hfp) _ hs'
  have key (i) : G.map (g i).op t = s i := by
    refine (hsep (Y i) (hY i) ((Sieve.ofArrows Y' g').pullback (g i))
      (((smallEtaleRingedSite B S hS F hF).J.over V).pullback_stable _ hcov')).ext fun Z₀ f hf ↦ ?_
    obtain ⟨j, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
    have hcomp : (c ≫ hh j) ≫ g (σ j) = f ≫ g i := by
      rw [Category.assoc, ← hfac j, ← hc]
    have h1 : G.map f.op (G.map (g i).op t) = G.map (c ≫ hh j).op (s (σ j)) := by
      rw [mc f (g i) t, hc, ← mc c (g' j) t, ht j, mc c (hh j) (s (σ j))]
    rw [h1, hs (σ j) i Z₀ (c ≫ hh j) f hcomp]
  refine ⟨t, key, fun t' (ht' : ∀ i, G.map (g i).op t' = s i) ↦ ?_⟩
  refine (hsep W hW (Sieve.ofArrows Y g) hcov).ext fun Z₀ f hf ↦ ?_
  obtain ⟨i, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
  rw [hb, ← mc b (g i) t', ← mc b (g i) t, ht' i, key i]

end Slice

/-! ### The sections of a cokernel of presheaves over affine charts -/

section Gamma

variable (hF : IsAlgebraicSpace B S hS F) {V : (smallEtaleRingedSite B S hS F hF).C}

/-- The regular functions of a chart `Z` as an algebra over those of `W`, for a morphism `Z ⟶ W`. -/
abbrev gammaAlgebra {Z W : Over V} (h : Z ⟶ W) : Algebra Γ(Sch(W), ⊤) Γ(Sch(Z), ⊤) :=
  RingHom.toAlgebra
    ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map h.left)).appTop.hom

/-- The sections of a presheaf of modules over a chart as a module over the regular functions. -/
abbrev gammaModule (M : PresheafOfModules.{t}
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V).obj)
    (Z : Over V) : Module Γ(Sch(Z), ⊤) (M.obj (op Z)) :=
  inferInstanceAs (Module
    ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op Z)) (M.obj (op Z)))

end Gamma

/-! ### Injectivity of restriction -/

section Injectivity

variable (hF : IsAlgebraicSpace B S hS F) {V : (smallEtaleRingedSite B S hS F hF).C} {K I : Type z}
  {Q P : SheafOfModules.{max t u}
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)}
  {N : PresheafOfModules.{max t u}
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V).obj}
  (κ : ∀ _ : K, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ Q)
  (ι : ∀ _ : I, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ P)
  (hQ : IsColimit (Cofan.mk Q κ)) (hP : IsColimit (Cofan.mk P ι))
  (a : Q ⟶ P) (π : P.val ⟶ N) (hπ : PresheafOfModules.IsPresheafCokernel a.val π)

include κ ι hQ hP hπ in
/-- The sections of a cokernel of presheaves over an affine chart `Z ⟶ W` are the base change of
those over the affine chart `W`. -/
theorem exists_gammaBaseChangeEquiv {Z W : Over V} (h : Z ⟶ W) (hW : IsAffine Sch(W))
    (hZ : IsAffine Sch(Z)) :
    let _ := gammaAlgebra B S hS F hF h
    let _ := gammaModule B S hS F hF N W
    let _ := gammaModule B S hS F hF N Z
    ∃ e : Γ(Sch(Z), ⊤) ⊗[Γ(Sch(W), ⊤)] N.obj (op W) ≃ₗ[Γ(Sch(Z), ⊤)] N.obj (op Z),
      ∀ n, e ((1 : Γ(Sch(Z), ⊤)) ⊗ₜ n) = N.restrictₛₗ h.op n := by
  intro _ _ _
  let R := ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V
  let _ : ∀ (M : PresheafOfModules.{max t u} R.obj) (X : Over V),
      Module Γ(Sch(X), ⊤) (M.obj (op X)) := gammaModule B S hS F hF
  let _ : ∀ M : PresheafOfModules.{max t u} R.obj, Module Γ(Sch(W), ⊤) (M.obj (op Z)) :=
    fun M ↦ Module.compHom _ (algebraMap Γ(Sch(W), ⊤) Γ(Sch(Z), ⊤))
  have _ : ∀ M : PresheafOfModules.{max t u} R.obj,
      IsScalarTower Γ(Sch(W), ⊤) Γ(Sch(Z), ⊤) (M.obj (op Z)) :=
    fun _ ↦ IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let r : ∀ M : PresheafOfModules.{max t u} R.obj,
      M.obj (op W) →ₗ[Γ(Sch(W), ⊤)] M.obj (op Z) := fun M ↦
    { toFun := fun c ↦ M.map h.op c
      map_add' := map_add (M.map h.op).hom
      map_smul' := fun c u ↦ (M.map_smul h.op c u).symm ▸ rfl }
  let bQ := fun X hX ↦ tautBasisOfIsAffineCoeffs B S hS F hF κ hQ X hX
    (sectionRingEquivGamma B S hS F hF X) (fun _ _ ↦ rfl)
  let bP := fun X hX ↦ tautBasisOfIsAffineCoeffs B S hS F hF ι hP X hX
    (sectionRingEquivGamma B S hS F hF X) (fun _ _ ↦ rfl)
  have hbQ := fun X hX ↦ tautBasisOfIsAffineCoeffs_apply B S hS F hF κ hQ X hX
    (sectionRingEquivGamma B S hS F hF X) (fun _ _ ↦ rfl)
  have hbP := fun X hX ↦ tautBasisOfIsAffineCoeffs_apply B S hS F hF ι hP X hX
    (sectionRingEquivGamma B S hS F hF X) (fun _ _ ↦ rfl)
  exact SheafOfModules.exists_baseChangeEquiv_of_isPresheafCokernel (N := N) κ ι h Γ(Sch(W), ⊤)
    Γ(Sch(Z), ⊤) (bQ W hW) (bQ Z hZ) (bP W hW) (bP Z hZ) (hbQ W hW) (hbQ Z hZ) (hbP W hW)
    (hbP Z hZ) (r Q.val) (fun _ ↦ rfl) (r P.val) (fun _ ↦ rfl) (r N) (fun _ ↦ rfl) a π hπ
    (a.val.app (op W)).hom (fun _ ↦ rfl) (π.app (op W)).hom (fun _ ↦ rfl)
    (a.val.app (op Z)).hom (fun _ ↦ rfl) (π.app (op Z)).hom (fun _ ↦ rfl)

include κ ι hQ hP hπ in
/-- The restriction of the sections of a cokernel of presheaves to a finite flat covering by affine
charts is injective. -/
theorem injective_map_of_isPresheafCokernel_of_fppf {ιi : Type*} [Finite ιi] (Z : Over V)
    (hZ : IsAffine Sch(Z))
    (Y : ιi → Over V) (g : ∀ i, Y i ⟶ Z)
    (hY : ∀ i, IsAffine Sch(Y i))
    (hfppf : Presieve.ofArrows
        (fun i ↦ Sch(Y i))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map (g i).left)) ∈
      Scheme.fppfPrecoverage Sch(Z)) :
    Function.Injective fun n : N.obj (op Z) ↦ fun i ↦ N.map (g i).op n := by
  let _ : ∀ i, Algebra Γ(Sch(Z), ⊤) Γ(Sch(Y i), ⊤) := fun i ↦ gammaAlgebra B S hS F hF (g i)
  have := faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage B S hS F Y g hZ hY hfppf
    fun _ ↦ rfl
  let _ : ∀ X : Over V, Module Γ(Sch(X), ⊤) (N.obj (op X)) := gammaModule B S hS F hF N
  choose e he using fun i ↦ exists_gammaBaseChangeEquiv B S hS F hF κ ι hQ hP a π hπ (g i) hZ (hY i)
  exact PresheafOfModules.injective_map_of_forall_injective_baseChange g Γ(Sch(Z), ⊤)
    (fun i ↦ Γ(Sch(Y i), ⊤)) (fun i ↦ (e i).toLinearMap.toAddMonoidHom)
    (fun i ↦ (e i).injective) he

include κ ι hQ hP hπ in
/-- The restriction of the sections of a cokernel of presheaves to a finite covering by affine
charts is injective. -/
theorem injective_map_of_isPresheafCokernel (Z : Over V)
    (hZ : IsAffine Sch(Z))
    {ιi : Type*} (Y : ιi → Over V) (g : ∀ i, Y i ⟶ Z)
    (hcov : Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z) :
    Function.Injective fun n : N.obj (op Z) ↦ fun i ↦ N.map (g i).op n := by
  obtain ⟨k, Y', g', hY'aff, hmem, -, hfppf⟩ :=
    exists_finite_affine_ofArrows_le_over B S hS F hF Z hZ (Sieve.ofArrows Y g) hcov
  intro s s' hss'
  refine injective_map_of_isPresheafCokernel_of_fppf B S hS F hF κ ι hQ hP a π hπ Z hZ Y' g'
    hY'aff hfppf (funext fun j ↦ ?_)
  obtain ⟨i, hh, hfac⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 (hmem j)
  have key : ∀ n : N.obj (op Z), N.map (g' j).op n = N.map hh.op (N.map (g i).op n) := fun n ↦ by
    rw [hfac]; exact N.map_comp_apply (g i).op hh.op n
  change N.map (g' j).op s = N.map (g' j).op s'
  have h0 : N.map (g i).op s = N.map (g i).op s' := congrFun hss' i
  rw [key s, key s', h0]

end Injectivity

/-! ### The two hypotheses of the surjectivity criterion for the categorical cokernel -/

section Cokernel

variable (hF : IsAlgebraicSpace B S hS F) {V : (smallEtaleRingedSite B S hS F hF).C} {K I : Type z}
  {Q P : SheafOfModules.{max t u}
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)}
  (κ : ∀ _ : K, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ Q)
  (ι : ∀ _ : I, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ P)
  (hQ : IsColimit (Cofan.mk Q κ)) (hP : IsColimit (Cofan.mk P ι)) (a : Q ⟶ P)

include κ ι hQ hP in
/-- The statement of `injective_map_of_isPresheafCokernel` for the cokernel in presheaves of
modules. -/
theorem injective_map_cokernel_of_isAffineOver :
    ∀ Z : Over V, IsAffine Sch(Z) →
      ∀ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ Z),
        (∀ i, IsAffine Sch(Y i)) →
        Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z →
          Function.Injective fun s : (cokernel a.val).obj (op Z) ↦
            fun i ↦ (cokernel a.val).map (g i).op s :=
  fun Z hZ _ Y g _ hcov ↦
    injective_map_of_isPresheafCokernel B S hS F hF κ ι hQ hP a (cokernel.π a.val)
      (PresheafOfModules.isPresheafCokernel_cokernelπ a.val) Z hZ Y g hcov

include κ ι hQ hP in
/-- The statement of `isSheafFor_affine_of_isSheafFor_fppf` for the cokernel in presheaves of
modules. -/
theorem isSheafFor_cokernel_affine_of_isSheafFor_fppf (W : Over V)
    (hW : IsAffine Sch(W))
    (hfppf : ∀ (k : ℕ) (Y' : Fin k → Over V) (g' : ∀ j, Y' j ⟶ W),
      (∀ j, IsAffine Sch(Y' j)) →
      Sieve.ofArrows Y' g' ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) W →
      Presieve.ofArrows
          (fun j ↦ Sch(Y' j))
          (fun j ↦ (BigFppfOver.toScheme B S hS).map
            ((SmallEtale.toOver B S hS F).map (g' j).left)) ∈
        Scheme.fppfPrecoverage Sch(W) →
        Presieve.IsSheafFor
          ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{max t u})
          (Presieve.ofArrows Y' g')) :
    ∀ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ W),
      (∀ i, IsAffine Sch(Y i)) →
      Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) W →
        Presieve.IsSheafFor
          ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{max t u})
          (Presieve.ofArrows Y g) :=
  fun _ Y g hY hcov ↦
    isSheafFor_affine_of_isSheafFor_fppf B S hS F hF _
      (fun Z hZ T hT ↦ isSeparatedFor_affine_of_injective_map B S hS F hF _
        (injective_map_cokernel_of_isAffineOver B S hS F hF κ ι hQ hP a) Z hZ T hT)
      W hW hfppf Y g hY hcov

end Cokernel

end SmallEtale

end AlgebraicGeometry.Space

end
