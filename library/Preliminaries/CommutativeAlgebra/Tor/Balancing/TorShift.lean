/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Tor/Balancing/TorShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# `Tor` in degrees zero and one, and the dimension shift for `Tor`

Let `M` be a module over a commutative ring `R`, `P₀ → M` a surjection from a projective module and
`K` its kernel. `Tor_i(M, -)` derives `M ⊗ -` and `Tor'_i(M, N)` derives `- ⊗ N`.

## Main definitions

* `torFlipIsoTor'`: `Tor_i(N, M) ≅ Tor'_i(M, N)`.
* `torIsoTor'.zeroIso`: `Tor_0(M, -) ≅ Tor'_0(M, -)`.
* `torIsoTor'.torShift`: `Tor_{j+2}(M, -) ≅ Tor_{j+1}(K, -)`.
* `torIsoTor'.oneKer`: the kernel of `K ⊗ - ⟶ P₀ ⊗ -`, to which `Tor_1(M, -)` is isomorphic.

## References

* [Stacks Project, Tag 00M3](https://stacks.math.columbia.edu/tag/00M3)
-/

@[expose] public section

open LinearMap Submodule

universe u

-- `torIsoTor'.fromLeftDerivedZero_natTrans`, `torIsoTor'.zeroIso`,
-- `lesShift.phi_preservesZeroMorphisms` and `lesShift.comp_naturality` rewrite through
-- `ModuleCat`/`Functor.leftDerived` bundling, which only unfolds with relaxed defeq transparency.
set_option backward.isDefEq.respectTransparency false

open CategoryTheory

variable (R : Type u) [CommRing R]

/-! ### The flip of `Tor` -/

open MonoidalCategory in
/-- For a fixed module `X`, the symmetric braiding `tensorLeft X ≅ tensorRight X` lifted
through `NatTrans.leftDerived · i` to an isomorphism of left-derived functors. -/
noncomputable def torFlipIsoTor'.derivedBraid (i : ℕ) (X : ModuleCat.{u} R) :
    (tensorLeft X).leftDerived i ≅ (tensorRight X).leftDerived i where
  hom := NatTrans.leftDerived (BraidedCategory.tensorLeftIsoTensorRight X).hom i
  inv := NatTrans.leftDerived (BraidedCategory.tensorLeftIsoTensorRight X).inv i
  hom_inv_id := by rw [← NatTrans.leftDerived_comp]; simp [NatTrans.leftDerived_id]
  inv_hom_id := by rw [← NatTrans.leftDerived_comp]; simp [NatTrans.leftDerived_id]

open MonoidalCategory in
/-- The comparison `Tor C i ≅ (Tor' C i).flip`, pointwise the lifted braiding `derivedBraid`. -/
noncomputable def torFlipIsoTor'.inner (i : ℕ) :
    Tor (ModuleCat.{u} R) i ≅ (Tor' (ModuleCat.{u} R) i).flip :=
  NatIso.ofComponents (fun X ↦ torFlipIsoTor'.derivedBraid R i X) (by
    intro X Y f
    change NatTrans.leftDerived ((tensoringLeft _).map f) i ≫ NatTrans.leftDerived _ i
       = NatTrans.leftDerived _ i ≫ NatTrans.leftDerived ((tensoringRight _).map f) i
    rw [← NatTrans.leftDerived_comp, ← NatTrans.leftDerived_comp]
    congr 1
    ext Z
    simp)

/-- The flip of `Tor` agrees with `Tor'`, via the symmetric braiding of `ModuleCat R` lifted
through `NatTrans.leftDerived`. -/
noncomputable def torFlipIsoTor' (i : ℕ) :
    (Tor (ModuleCat.{u} R) i).flip ≅ Tor' (ModuleCat.{u} R) i :=
  (flipFunctor _ _ _).mapIso (torFlipIsoTor'.inner R i) ≪≫ eqToIso (Functor.flip_flip _)

/-! ### Degree zero -/

/-- The first syzygy of `M`: the kernel of the projective cover map `Projective.π M ↠ M`. -/
noncomputable def torIsoTor'.syzygy (M : ModuleCat.{u} R) : ModuleCat.{u} R :=
  Limits.kernel (Projective.π M)

/-- Naturality of `Functor.fromLeftDerivedZero` in the functor argument: for a natural
transformation `α : F ⟶ G` between additive functors, the degree-0 comparison maps
`fromLeftDerivedZero` commute with `α`. -/
theorem torIsoTor'.fromLeftDerivedZero_natTrans
    {C D : Type*} [Category C] [Category D] [Abelian C] [HasProjectiveResolutions C] [Abelian D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) :
    NatTrans.leftDerived α 0 ≫ G.fromLeftDerivedZero = F.fromLeftDerivedZero ≫ α := by
  ext X
  let P := projectiveResolution X
  let β := (NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex
  have h₁ : HomologicalComplex.homologyMap β 0 ≫ (ChainComplex.isoHomologyι₀ _).hom =
      (ChainComplex.isoHomologyι₀ _).hom ≫ HomologicalComplex.opcyclesMap β 0 := by
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
    exact ChainComplex.isoHomologyι₀_inv_naturality β
  have h₂ : HomologicalComplex.opcyclesMap β 0 ≫ P.fromLeftDerivedZero' G =
      P.fromLeftDerivedZero' F ≫ α.app X := by
    rw [← cancel_epi (HomologicalComplex.pOpcycles
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) 0),
      HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
    exact (α.naturality _).symm
  rw [NatTrans.comp_app, NatTrans.comp_app, P.fromLeftDerivedZero_eq G, P.fromLeftDerivedZero_eq F,
    P.leftDerived_app_eq, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
    Category.assoc, ← h₂, ← reassoc_of% h₁]
  rfl

open MonoidalCategory in
/-- The degree-0 component `(Tor C 0).obj M ≅ (Tor' C 0).obj M`: both are naturally the tensor
functor `M ⊗ -`, via `Functor.leftDerivedZeroIsoSelf`. -/
noncomputable def torIsoTor'.zeroIso (M : ModuleCat.{u} R) :
    (Tor (ModuleCat.{u} R) 0).obj M ≅ (Tor' (ModuleCat.{u} R) 0).obj M :=
  NatIso.ofComponents
    (fun N ↦ (Functor.leftDerivedZeroIsoSelf (tensorLeft M)).app N ≪≫
      ((Functor.leftDerivedZeroIsoSelf (tensorRight N)).app M).symm)
    (by
      intro N N' g
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
        Functor.leftDerivedZeroIsoSelf_hom]
      change ((tensorLeft M).leftDerived 0).map g ≫ (tensorLeft M).fromLeftDerivedZero.app N'
            ≫ (tensorRight N').leftDerivedZeroIsoSelf.inv.app M
          = ((tensorLeft M).fromLeftDerivedZero.app N ≫ (tensorRight
              N).leftDerivedZeroIsoSelf.inv.app M)
            ≫ (NatTrans.leftDerived ((tensoringRight (ModuleCat.{u} R)).map g) 0).app M
      have hnatL := (tensorLeft M).fromLeftDerivedZero.naturality g
      rw [← Category.assoc, hnatL, Category.assoc, Category.assoc]
      congr 1
      have hhelp := torIsoTor'.fromLeftDerivedZero_natTrans
        ((tensoringRight (ModuleCat.{u} R)).map g)
      have hinv : (tensorRight N).leftDerivedZeroIsoSelf.inv
          ≫ NatTrans.leftDerived ((tensoringRight (ModuleCat.{u} R)).map g) 0
          = (tensoringRight (ModuleCat.{u} R)).map g
              ≫ (tensorRight N').leftDerivedZeroIsoSelf.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        simp only [Functor.leftDerivedZeroIsoSelf_hom]
        exact hhelp
      have h2 := NatTrans.congr_app hinv M
      simp only [NatTrans.comp_app] at h2
      exact h2.symm)

/-! ### `Tor` of a flat module -/

/-- The short complex `0 → syzygy M → Projective.over M → M → 0`, with
`f = kernel.ι (Projective.π M)` and `g = Projective.π M`. -/
noncomputable def torIsoTor'.syzygySC (M : ModuleCat.{u} R) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (Limits.kernel.ι (Projective.π M)) (Projective.π M)
    (by simp)

/-- The syzygy short complex is short exact. -/
theorem torIsoTor'.syzygySC_shortExact (M : ModuleCat.{u} R) :
    (torIsoTor'.syzygySC R M).ShortExact where
  exact := ShortComplex.exact_kernel _
  mono_f := by dsimp [torIsoTor'.syzygySC]; infer_instance
  epi_g := by dsimp [torIsoTor'.syzygySC]; infer_instance

open MonoidalCategory in
/-- For a flat object `P`, the higher `Tor` in the *first* variable vanishes:
`Tor_{n+1}(P, N) = 0`. -/
@[ega "0 6.1.1" "(a) ⇒ (b)",
  ega "III 6.5.8" "Affine case",
  sga "1 IV 5.2" "B = A: (ii) ⇒ (i)",
  sga "1 IV 5.5" "(i)⇒(ii)",
  sga "4 XVII 4.1.9" "special case",
  sga "6 III 1.5" "special case",
  sga "7 VIII 1.2" "special case"]
theorem torIsoTor'.tor_flat_isZero (P N : ModuleCat.{u} R) [Module.Flat R P] (n : ℕ) :
    Limits.IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj P).obj N) := by
  have hiso := (projectiveResolution N).isoLeftDerivedObj (tensorLeft P) (n + 1)
  refine Limits.IsZero.of_iso ?_ hiso
  have hexact : ((projectiveResolution N).complex.sc (n + 1)).Exact :=
    (HomologicalComplex.exactAt_iff _ _).mp
      ((projectiveResolution N).complex_exactAt_succ n)
  have hmap : (((tensorLeft P).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (projectiveResolution N).complex).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff]
    exact hexact.map_of_preservesLeftHomologyOf (tensorLeft P)
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp hmap

/-! ### Dimension shift from a short exact sequence with flat middle term

For a short exact sequence `S : 0 → A → B → C → 0` of objects whose middle term `B` is flat,
the connecting maps of the `Tor` long exact sequence give an isomorphism
`(Tor (n+2)).obj C ≅ (Tor (n+1)).obj A` of functors `C ⥤ C` in the second variable `N`: both
flanking terms `Tor_{n+2}(B, -)` and `Tor_{n+1}(B, -)` vanish by `tor_flat_isZero`.

The shift `(n+1) ↦ n` is false at `n = 0`: there the bottom of the long exact sequence is
`0 → Tor₁(C, N) → A⊗N → B⊗N`, so `Tor₁(C, N) ≅ ker (A⊗N → B⊗N)`, a proper submodule of
`A⊗N = (Tor 0).obj A` in general — take `R = ℤ` and `0 → ℤ →⁽ˣ²⁾ ℤ → ℤ/2 → 0` with `N = ℤ`, where
the left side is `0` and the right side is `ℤ`.
-/
section lesShiftAux
open CategoryTheory.Limits MonoidalCategory CategoryTheory.ShortComplex
open HomologicalComplex.HomologySequence

/-- The bifunctor `X ↦ (tensorLeft X).mapHomologicalComplex`. -/
noncomputable def lesShift.phiBi :
    ModuleCat.{u} R ⥤ HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ) ⥤
      HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ) where
  obj X := (tensorLeft X).mapHomologicalComplex (ComplexShape.down ℕ)
  map {X Y} f := NatTrans.mapHomologicalComplex
    ((tensoringLeft (ModuleCat.{u} R)).map f) (ComplexShape.down ℕ)
  map_id := by intro X; simp
  map_comp := by intro X Y Z f g; simp

/-- The functor `X ↦ X ⊗ Q_•` for a fixed complex `Q`. -/
noncomputable def lesShift.phi
    (Q : HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)) :
    ModuleCat.{u} R ⥤ HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ) :=
  (lesShift.phiBi R).flip.obj Q

/-- `lesShift.phi R Q` preserves zero morphisms. -/
instance (priority := 100000) lesShift.phi_preservesZeroMorphisms
    (Q : HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)) :
    (lesShift.phi R Q).PreservesZeroMorphisms where
  map_zero X Y := by dsimp [lesShift.phi, lesShift.phiBi]; ext i; simp

/-- Tensoring the short exact sequence `S` (in the first variable) with the projective resolution
of `N` gives a short exact sequence of complexes. -/
theorem lesShift.ses (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (N : ModuleCat.{u} R) :
    (S.map (lesShift.phi R (projectiveResolution N).complex)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  change (S.map (tensorRight ((projectiveResolution N).complex.X q))).ShortExact
  have hflat : Module.Flat R ((projectiveResolution N).complex.X q) := by infer_instance
  have := Limits.preservesFiniteLimits_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight ((projectiveResolution N).complex.X q))
  exact hS.map_of_exact _

/-- If `a ≫ p.hom = q.hom ≫ b`, then `b ≫ p.inv = q.inv ≫ a`. -/
theorem lesShift.comp_inv_eq_inv_comp_of_comm {C : Type*} [Category C] {A A' B B' : C}
    (a : A ⟶ A') (p : A' ≅ B') (q : A ≅ B) (b : B ⟶ B')
    (hC : a ≫ p.hom = q.hom ≫ b) :
    b ≫ p.inv = q.inv ≫ a := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hC]

/-- The per-`N` component of `lesShift`: the connecting isomorphism of the tensored short exact
sequence of complexes, transported to `Tor` along `isoLeftDerivedObj`. -/
@[ega "III 7.6.11" "more general"]
noncomputable def lesShift.comp (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) (N : ModuleCat.{u} R) :
    (((Tor (ModuleCat.{u} R) (n + 2)).obj S.X₃).obj N)
      ≅ (((Tor (ModuleCat.{u} R) (n + 1)).obj S.X₁).obj N) :=
  ((projectiveResolution N).isoLeftDerivedObj (tensorLeft S.X₃) (n+2)) ≪≫
    (lesShift.ses R S hS N).δIso (n+2) (n+1) (by simp [ComplexShape.down_Rel])
      (Limits.IsZero.of_iso (torIsoTor'.tor_flat_isZero R S.X₂ N (n+1))
            ((projectiveResolution N).isoLeftDerivedObj (tensorLeft S.X₂) (n+2)).symm)
      (Limits.IsZero.of_iso (torIsoTor'.tor_flat_isZero R S.X₂ N n)
            ((projectiveResolution N).isoLeftDerivedObj (tensorLeft S.X₂) (n+1)).symm) ≪≫
    ((projectiveResolution N).isoLeftDerivedObj (tensorLeft S.X₁) (n + 1)).symm

/-- Naturality of `lesShift.comp` with respect to any morphism `ψ` of the tensored short exact
sequences of complexes, once the outer `isoLeftDerivedObj` squares commute. -/
private theorem lesShift.comp_naturality_of_comm {S S' : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (hS' : S'.ShortExact) [Module.Flat R S.X₂] [Module.Flat R S'.X₂]
    (n : ℕ) {N N' : ModuleCat.{u} R}
    (ψ : S.map (lesShift.phi R (projectiveResolution N).complex) ⟶
      S'.map (lesShift.phi R (projectiveResolution N').complex))
    (F₃ : ((Tor (ModuleCat.{u} R) (n + 2)).obj S.X₃).obj N ⟶
      ((Tor (ModuleCat.{u} R) (n + 2)).obj S'.X₃).obj N')
    (F₁ : ((Tor (ModuleCat.{u} R) (n + 1)).obj S.X₁).obj N ⟶
      ((Tor (ModuleCat.{u} R) (n + 1)).obj S'.X₁).obj N')
    (hA : F₃ ≫ ((projectiveResolution N').isoLeftDerivedObj (tensorLeft S'.X₃) (n + 2)).hom
      = ((projectiveResolution N).isoLeftDerivedObj (tensorLeft S.X₃) (n + 2)).hom ≫
        HomologicalComplex.homologyMap ψ.τ₃ (n + 2))
    (hC : F₁ ≫ ((projectiveResolution N').isoLeftDerivedObj (tensorLeft S'.X₁) (n + 1)).hom
      = ((projectiveResolution N).isoLeftDerivedObj (tensorLeft S.X₁) (n + 1)).hom ≫
        HomologicalComplex.homologyMap ψ.τ₁ (n + 1)) :
    F₃ ≫ (lesShift.comp R S' hS' n N').hom = (lesShift.comp R S hS n N).hom ≫ F₁ := by
  have hB := δ_naturality ψ (lesShift.ses R S hS N) (lesShift.ses R S' hS' N') (n + 2)
    (n + 1) (by simp [ComplexShape.down_Rel])
  have hC' := lesShift.comp_inv_eq_inv_comp_of_comm _ _ _ _ hC
  simp only [lesShift.comp, Iso.trans_hom, Iso.symm_hom, ShortComplex.ShortExact.δIso, asIso_hom,
    Category.assoc]
  rw [← Category.assoc, hA, Category.assoc,
      ← Category.assoc (HomologicalComplex.homologyMap ψ.τ₃ (n+2)), ← hB, Category.assoc, hC']

/-- Naturality in `N` of the component iso `lesShift.comp`. -/
theorem lesShift.comp_naturality (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((Tor (ModuleCat.{u} R) (n+2)).obj S.X₃).map g ≫ (lesShift.comp R S hS n N').hom
      = (lesShift.comp R S hS n N).hom ≫ ((Tor (ModuleCat.{u} R) (n+1)).obj S.X₁).map g := by
  let φ := ProjectiveResolution.lift g (projectiveResolution N) (projectiveResolution N')
  have hφ : φ.f 0 ≫ (projectiveResolution N').π.f 0 = (projectiveResolution N).π.f 0 ≫ g :=
    ProjectiveResolution.lift_commutes_zero g _ _
  exact lesShift.comp_naturality_of_comm R hS hS n (S.mapNatTrans ((lesShift.phiBi R).flip.map φ))
    _ _
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality g
      (projectiveResolution N) (projectiveResolution N') φ hφ (tensorLeft S.X₃) (n+2))
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality g
      (projectiveResolution N) (projectiveResolution N') φ hφ (tensorLeft S.X₁) (n+1))

/-- Naturality of `isoLeftDerivedObj` in the first variable `f : X ⟶ Y`, at a fixed `N`. -/
private theorem lesShift.isoLeftDerivedObj_hom_naturality_left {X Y : ModuleCat.{u} R}
    (f : X ⟶ Y) (k : ℕ) (N : ModuleCat.{u} R) :
    ((Tor (ModuleCat.{u} R) k).map f).app N ≫
        ((projectiveResolution N).isoLeftDerivedObj (tensorLeft Y) k).hom
      = ((projectiveResolution N).isoLeftDerivedObj (tensorLeft X) k).hom ≫
        HomologicalComplex.homologyMap
          ((lesShift.phi R (projectiveResolution N).complex).map f) k := by
  have h := ProjectiveResolution.leftDerived_app_eq
    ((tensoringLeft (ModuleCat.{u} R)).map f) (projectiveResolution N) k
  rw [show ((Tor (ModuleCat.{u} R) k).map f).app N
        = (NatTrans.leftDerived ((tensoringLeft (ModuleCat.{u} R)).map f) k).app N from rfl,
    h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Naturality of the component iso `lesShift.comp` at a fixed `N` in the short exact sequence,
for a morphism `Φ : S ⟶ S'` of short exact sequences. -/
theorem lesShift.comp_naturality_S {S S' : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (hS' : S'.ShortExact) [Module.Flat R S.X₂] [Module.Flat R S'.X₂]
    (n : ℕ) (Φ : S ⟶ S') (N : ModuleCat.{u} R) :
    ((Tor (ModuleCat.{u} R) (n+2)).map Φ.τ₃).app N ≫ (lesShift.comp R S' hS' n N).hom
      = (lesShift.comp R S hS n N).hom ≫ ((Tor (ModuleCat.{u} R) (n+1)).map Φ.τ₁).app N :=
  lesShift.comp_naturality_of_comm R hS hS' n
    ((lesShift.phi R (projectiveResolution N).complex).mapShortComplex.map Φ) _ _
    (lesShift.isoLeftDerivedObj_hom_naturality_left R Φ.τ₃ (n+2) N)
    (lesShift.isoLeftDerivedObj_hom_naturality_left R Φ.τ₁ (n+1) N)

/-- The dimension shift `(Tor (n+2)).obj S.X₃ ≅ (Tor (n+1)).obj S.X₁` for a short exact
sequence `S` with flat middle term, as an isomorphism of functors in the second variable. -/
@[ega "III 7.6.11" "more general"]
noncomputable def torIsoTor'.torDimensionShift (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) [Module.Flat R S.X₂] (n : ℕ) :
    (Tor (ModuleCat.{u} R) (n + 2)).obj S.X₃
      ≅ (Tor (ModuleCat.{u} R) (n + 1)).obj S.X₁ :=
  NatIso.ofComponents (fun N ↦ lesShift.comp R S hS n N)
    (fun g ↦ lesShift.comp_naturality R S hS n g)

end lesShiftAux

/-- `Projective.over M`, the middle term of the syzygy sequence, is flat. -/
theorem torIsoTor'.torShift_flat_mid (M : ModuleCat.{u} R) :
    Module.Flat R (torIsoTor'.syzygySC R M).X₂ := by
  have : (torIsoTor'.syzygySC R M).X₂ = Projective.over M := rfl
  rw [this]
  infer_instance

/-- The dimension shift `(Tor C (j+2)).obj M ≅ (Tor C (j+1)).obj K` for `Tor`, natural in `N`,
where `K = torIsoTor'.syzygy M`. -/
noncomputable def torIsoTor'.torShift (j : ℕ) (M : ModuleCat.{u} R) :
    (Tor (ModuleCat.{u} R) (j + 2)).obj M
      ≅ (Tor (ModuleCat.{u} R) (j + 1)).obj (torIsoTor'.syzygy R M) :=
  haveI : Module.Flat R (torIsoTor'.syzygySC R M).X₂ := torIsoTor'.torShift_flat_mid R M
  torIsoTor'.torDimensionShift R (torIsoTor'.syzygySC R M)
    (torIsoTor'.syzygySC_shortExact R M) j

/-! ### Degree one -/

open MonoidalCategory in
/-- The kernel functor `N ↦ ker(K ⊗ N → P₀ ⊗ N)`, where `K = syzygy M ↪ P₀ = Projective.over M`
via `kernel.ι (Projective.π M)`: the kernel, in the abelian functor category `C ⥤ C`, of
`(tensoringLeft C).map (kernel.ι _) : tensorLeft K ⟶ tensorLeft P₀`. -/
noncomputable def torIsoTor'.oneKer (M : ModuleCat.{u} R) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  Limits.kernel ((tensoringLeft (ModuleCat.{u} R)).map
    (Limits.kernel.ι (Projective.π M)))

section oneIsoTorKerAux
open CategoryTheory.Limits MonoidalCategory CategoryTheory.ShortComplex
open HomologicalComplex.HomologySequence

/-- The tensored syzygy short complex of complexes, as a function of `N`:
`0 → K⊗Q_•(N) → P₀⊗Q_•(N) → M⊗Q_•(N) → 0`. -/
noncomputable def torIsoTor'.oneIsoTKS (M N : ModuleCat.{u} R) :
    ShortComplex (HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)) :=
  (torIsoTor'.syzygySC R M).map
    (lesShift.phi R (projectiveResolution N).complex)

/-- `S(N)` is short exact (degreewise short exact since each `Q_q` is flat). -/
theorem torIsoTor'.oneIsoTKS_shortExact (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoTKS R M N).ShortExact :=
  lesShift.ses R _ (torIsoTor'.syzygySC_shortExact R M) N

/-- `e1`: `Tor_1(M,N) ≅ H_1(S(N).X₃)`, where `S(N).X₃ = M ⊗ Q_•(N)`. -/
noncomputable def torIsoTor'.oneIsoTKE1 (M N : ModuleCat.{u} R) :
    ((Tor (ModuleCat.{u} R) 1).obj M).obj N ≅ (torIsoTor'.oneIsoTKS R M N).X₃.homology 1 :=
  (projectiveResolution N).isoLeftDerivedObj (tensorLeft M) 1

/-- The middle complex of `S(N)` has vanishing degree-1 homology (since `P₀` is flat). -/
theorem torIsoTor'.oneIsoTK_hP (M N : ModuleCat.{u} R) :
    Limits.IsZero ((torIsoTor'.oneIsoTKS R M N).X₂.homology 1) := by
  have : Module.Flat R ((torIsoTor'.syzygySC R M).X₂) :=
    torIsoTor'.torShift_flat_mid R M
  have hz := torIsoTor'.tor_flat_isZero R ((torIsoTor'.syzygySC R M).X₂) N 0
  exact Limits.IsZero.of_iso hz
    ((projectiveResolution N).isoLeftDerivedObj
      (tensorLeft ((torIsoTor'.syzygySC R M).X₂)) 1).symm

/-- `e3`: `H_1(S(N).X₃) ≅ kernel (homologyMap S(N).f 0)`. -/
noncomputable def torIsoTor'.oneIsoTKE3 (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoTKS R M N).X₃.homology 1 ≅
      Limits.kernel (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N).f 0) :=
  haveI hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp [ComplexShape.down_Rel]
  haveI hmono : Mono ((torIsoTor'.oneIsoTKS_shortExact R M N).δ 1 0 hrel) :=
    (torIsoTor'.oneIsoTKS_shortExact R M N).mono_δ 1 0 hrel (torIsoTor'.oneIsoTK_hP R M N)
  IsLimit.conePointUniqueUpToIso
    ((torIsoTor'.oneIsoTKS_shortExact R M N).homology_exact₁ 1 0 hrel).fIsKernel
    (Limits.limit.isLimit _)

/-- The degree-0 comparison `p : H_0(S(N).X₁) ≅ K ⊗ N`. -/
noncomputable def torIsoTor'.oneIsoTKP (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoTKS R M N).X₁.homology 0 ≅
      (tensorLeft (torIsoTor'.syzygy R M)).obj N :=
  ((projectiveResolution N).isoLeftDerivedObj
      (tensorLeft (torIsoTor'.syzygy R M)) 0).symm ≪≫
    (Functor.leftDerivedZeroIsoSelf (tensorLeft (torIsoTor'.syzygy R M))).app N

/-- The degree-0 comparison `q : H_0(S(N).X₂) ≅ P₀ ⊗ N`. -/
noncomputable def torIsoTor'.oneIsoTKQ (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoTKS R M N).X₂.homology 0 ≅
      (tensorLeft ((torIsoTor'.syzygySC R M).X₂)).obj N :=
  ((projectiveResolution N).isoLeftDerivedObj
      (tensorLeft ((torIsoTor'.syzygySC R M).X₂)) 0).symm ≪≫
    (Functor.leftDerivedZeroIsoSelf
      (tensorLeft ((torIsoTor'.syzygySC R M).X₂))).app N

/-- The `oneKer` defining map at `N` (Tor side): `K ⊗ N → P₀ ⊗ N`. -/
noncomputable def torIsoTor'.oneIsoTKκ (M N : ModuleCat.{u} R) :
    (tensorLeft (torIsoTor'.syzygy R M)).obj N ⟶
      (tensorLeft ((torIsoTor'.syzygySC R M).X₂)).obj N :=
  ((tensoringLeft (ModuleCat.{u} R)).map (Limits.kernel.ι (Projective.π M))).app N

/-- The comm square identifying `homologyMap S(N).f 0` with `κ`. -/
theorem torIsoTor'.oneIsoTK_hsq (M N : ModuleCat.{u} R) :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N).f 0
        ≫ (torIsoTor'.oneIsoTKQ R M N).hom
      = (torIsoTor'.oneIsoTKP R M N).hom ≫ torIsoTor'.oneIsoTKκ R M N := by
  change HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N).f 0 ≫
      ((projectiveResolution N).isoLeftDerivedObj
          (tensorLeft ((torIsoTor'.syzygySC R M).X₂)) 0).inv ≫
        (Functor.leftDerivedZeroIsoSelf
          (tensorLeft ((torIsoTor'.syzygySC R M).X₂))).hom.app N
    = (((projectiveResolution N).isoLeftDerivedObj
          (tensorLeft (torIsoTor'.syzygy R M)) 0).inv ≫
        (Functor.leftDerivedZeroIsoSelf
          (tensorLeft (torIsoTor'.syzygy R M))).hom.app N) ≫
        torIsoTor'.oneIsoTKκ R M N
  let α := (tensoringLeft (ModuleCat.{u} R)).map (Limits.kernel.ι (Projective.π M))
  let P := projectiveResolution N
  have h₁ : HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N).f 0 ≫
        (P.isoLeftDerivedObj (tensorLeft ((torIsoTor'.syzygySC R M).X₂)) 0).inv =
      (P.isoLeftDerivedObj (tensorLeft (torIsoTor'.syzygy R M)) 0).inv ≫
        (NatTrans.leftDerived α 0).app N :=
    (Iso.eq_inv_comp _).2 (P.leftDerived_app_eq α 0).symm
  have h₂ := congrArg (NatTrans.app · N) (torIsoTor'.fromLeftDerivedZero_natTrans α)
  rw [reassoc_of% h₁, Category.assoc]
  exact congrArg _ h₂

/-- `e4`: `kernel (homologyMap S(N).f 0) ≅ kernel κ`. -/
noncomputable def torIsoTor'.oneIsoTKE4 (M N : ModuleCat.{u} R) :
    Limits.kernel (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N).f 0) ≅
      Limits.kernel (torIsoTor'.oneIsoTKκ R M N) :=
  Limits.kernel.mapIso (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N).f 0)
    (torIsoTor'.oneIsoTKκ R M N) (torIsoTor'.oneIsoTKP R M N) (torIsoTor'.oneIsoTKQ R M N)
    (torIsoTor'.oneIsoTK_hsq R M N)

/-- `e5`: `kernel κ ≅ (oneKer M).obj N`. -/
noncomputable def torIsoTor'.oneIsoTKE5 (M N : ModuleCat.{u} R) :
    Limits.kernel (torIsoTor'.oneIsoTKκ R M N) ≅ (torIsoTor'.oneKer R M).obj N :=
  (PreservesKernel.iso ((evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj N)
    ((tensoringLeft (ModuleCat.{u} R)).map (Limits.kernel.ι (Projective.π M)))).symm

/-- The per-`N` component of `oneIsoTorKer`, assembled from the four steps. -/
@[ega "IV 11.2.3" "Tor₁ᴬ(M, special case"]
noncomputable def torIsoTor'.oneIsoTKComp (M N : ModuleCat.{u} R) :
    ((Tor (ModuleCat.{u} R) 1).obj M).obj N ≅ (torIsoTor'.oneKer R M).obj N :=
  torIsoTor'.oneIsoTKE1 R M N ≪≫ torIsoTor'.oneIsoTKE3 R M N ≪≫
    torIsoTor'.oneIsoTKE4 R M N ≪≫ torIsoTor'.oneIsoTKE5 R M N

/-- The lift of `g : N ⟶ N'` to projective resolutions. -/
noncomputable def torIsoTor'.oneIsoTKLift
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    (projectiveResolution N).complex ⟶ (projectiveResolution N').complex :=
  ProjectiveResolution.lift g (projectiveResolution N) (projectiveResolution N')

/-- The lift `oneIsoTKLift g` is compatible in degree `0` with the augmentations:
`lift.f 0 ≫ π' = π ≫ g`. -/
theorem torIsoTor'.oneIsoTKLift_comm
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    (torIsoTor'.oneIsoTKLift R g).f 0 ≫ (projectiveResolution N').π.f 0
      = (projectiveResolution N).π.f 0 ≫ g :=
  ProjectiveResolution.lift_commutes_zero g _ _

/-- The morphism of short complexes of complexes `S(N) ⟶ S(N')` induced by `g`. -/
noncomputable def torIsoTor'.oneIsoTKφ (M : ModuleCat.{u} R)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    torIsoTor'.oneIsoTKS R M N ⟶ torIsoTor'.oneIsoTKS R M N' :=
  (torIsoTor'.syzygySC R M).mapNatTrans
    ((lesShift.phiBi R).flip.map (torIsoTor'.oneIsoTKLift R g))

/-- Naturality in `N` of the comparison `e1 : Tor_1(M, N) ≅ H_1(M ⊗ Q_•(N))`. -/
theorem torIsoTor'.oneIsoTKE1_naturality (M : ModuleCat.{u} R)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((Tor (ModuleCat.{u} R) 1).obj M).map g ≫ (torIsoTor'.oneIsoTKE1 R M N').hom
      = (torIsoTor'.oneIsoTKE1 R M N).hom ≫
        HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₃ 1 :=
  ProjectiveResolution.isoLeftDerivedObj_hom_naturality g
    (projectiveResolution N) (projectiveResolution N')
    (torIsoTor'.oneIsoTKLift R g) (torIsoTor'.oneIsoTKLift_comm R g)
    (tensorLeft M) 1

/-- `e3` characterization: `e3.hom ≫ kernel.ι = δ`. -/
theorem torIsoTor'.oneIsoTKE3_hom_ι (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoTKE3 R M N).hom ≫
        Limits.kernel.ι (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N).f 0)
      = (torIsoTor'.oneIsoTKS_shortExact R M N).δ 1 0 (by simp [ComplexShape.down_Rel]) := by
  dsimp only [torIsoTor'.oneIsoTKE3]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ (Limits.limit.isLimit _) WalkingParallelPair.zero

/-- Commutativity of the degree-0 homology square induced by `g`. -/
theorem torIsoTor'.oneIsoTK_kerComm (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N).f 0 ≫
        HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₂ 0
      = HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₁ 0 ≫
        HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N').f 0 := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  exact (torIsoTor'.oneIsoTKφ R M g).comm₁₂.symm

/-- `e3` naturality square. -/
@[reassoc]
theorem torIsoTor'.oneIsoTKE3_naturality (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₃ 1 ≫
        (torIsoTor'.oneIsoTKE3 R M N').hom
      = (torIsoTor'.oneIsoTKE3 R M N).hom ≫
        Limits.kernel.map _ _ (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₁ 0)
          (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₂ 0)
          (torIsoTor'.oneIsoTK_kerComm R M g) := by
  apply (cancel_mono (Limits.kernel.ι
    (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N').f 0))).mp
  rw [Category.assoc, Category.assoc, torIsoTor'.oneIsoTKE3_hom_ι,
    Limits.kernel.lift_ι, ← Category.assoc, torIsoTor'.oneIsoTKE3_hom_ι]
  have hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp [ComplexShape.down_Rel]
  exact (HomologicalComplex.HomologySequence.δ_naturality (torIsoTor'.oneIsoTKφ R M g)
    (torIsoTor'.oneIsoTKS_shortExact R M N) (torIsoTor'.oneIsoTKS_shortExact R M N')
    1 0 hrel).symm

/-- The natural transformation defining `oneKer M`. -/
noncomputable def torIsoTor'.oneIsoTKη (M : ModuleCat.{u} R) :
    (tensoringLeft (ModuleCat.{u} R)).obj (torIsoTor'.syzygy R M) ⟶
      (tensoringLeft (ModuleCat.{u} R)).obj ((torIsoTor'.syzygySC R M).X₂) :=
  (tensoringLeft (ModuleCat.{u} R)).map (Limits.kernel.ι (Projective.π M))

/-- `e5` compatibility with `kernel.ι`. -/
@[reassoc]
theorem torIsoTor'.oneIsoTKE5_hom_ι (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoTKE5 R M N).hom ≫ (Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).app N
      = Limits.kernel.ι (torIsoTor'.oneIsoTKκ R M N) := by
  dsimp only [torIsoTor'.oneIsoTKE5]
  exact PreservesKernel.iso_inv_ι ((evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj N)
    (torIsoTor'.oneIsoTKη R M)

/-- Naturality of the degree-0 comparison `p`. -/
theorem torIsoTor'.oneIsoTKP_naturality (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₁ 0 ≫
        (torIsoTor'.oneIsoTKP R M N').hom
      = (torIsoTor'.oneIsoTKP R M N).hom ≫
        ((tensoringLeft (ModuleCat.{u} R)).obj (torIsoTor'.syzygy R M)).map g := by
  have hτ₁ : HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₁ 0
      = ((projectiveResolution N).isoLeftDerivedObj
            (tensorLeft (torIsoTor'.syzygy R M)) 0).inv ≫
          ((tensorLeft (torIsoTor'.syzygy R M)).leftDerived 0).map g ≫
          ((projectiveResolution N').isoLeftDerivedObj
            (tensorLeft (torIsoTor'.syzygy R M)) 0).hom := by
    have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality g
      (projectiveResolution N) (projectiveResolution N')
      (torIsoTor'.oneIsoTKLift R g) (torIsoTor'.oneIsoTKLift_comm R g)
      (tensorLeft (torIsoTor'.syzygy R M)) 0
    change ((tensorLeft (torIsoTor'.syzygy R M)).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).map
          (torIsoTor'.oneIsoTKLift R g)
        = ((projectiveResolution N).isoLeftDerivedObj
            (tensorLeft (torIsoTor'.syzygy R M)) 0).inv ≫
          ((tensorLeft (torIsoTor'.syzygy R M)).leftDerived 0).map g ≫
          ((projectiveResolution N').isoLeftDerivedObj
            (tensorLeft (torIsoTor'.syzygy R M)) 0).hom
    rw [h, Iso.inv_hom_id_assoc]
  dsimp only [torIsoTor'.oneIsoTKP]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.leftDerivedZeroIsoSelf_hom,
    Category.assoc]
  rw [hτ₁]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  have hnatL := (tensorLeft (torIsoTor'.syzygy R M)).fromLeftDerivedZero.naturality g
  rw [hnatL]

/-- `e4` compatibility with `kernel.ι`. -/
@[reassoc]
theorem torIsoTor'.oneIsoTKE4_hom_ι (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoTKE4 R M N).hom ≫ Limits.kernel.ι (torIsoTor'.oneIsoTKκ R M N)
      = Limits.kernel.ι (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M N).f 0) ≫
        (torIsoTor'.oneIsoTKP R M N).hom := by
  dsimp only [torIsoTor'.oneIsoTKE4, Limits.kernel.mapIso]
  exact Limits.kernel.lift_ι _ _ _

/-- The combined `e4 ≫ e5` naturality square. -/
theorem torIsoTor'.oneIsoTKE45_naturality (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    Limits.kernel.map _ _ (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₁ 0)
          (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKφ R M g).τ₂ 0)
          (torIsoTor'.oneIsoTK_kerComm R M g) ≫
        ((torIsoTor'.oneIsoTKE4 R M N').hom ≫ (torIsoTor'.oneIsoTKE5 R M N').hom)
      = ((torIsoTor'.oneIsoTKE4 R M N).hom ≫ (torIsoTor'.oneIsoTKE5 R M N).hom) ≫
        (torIsoTor'.oneKer R M).map g := by
  apply (cancel_mono ((Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).app N')).mp
  have hιnat : (torIsoTor'.oneKer R M).map g ≫ (Limits.kernel.ι (torIsoTor'.oneIsoTKη R
      M)).app N'
      = (Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).app N ≫
        ((tensoringLeft (ModuleCat.{u} R)).obj (torIsoTor'.syzygy R M)).map g :=
    (Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).naturality g
  simp only [Category.assoc]
  rw [hιnat]
  simp only [torIsoTor'.oneIsoTKE5_hom_ι_assoc, torIsoTor'.oneIsoTKE5_hom_ι,
    torIsoTor'.oneIsoTKE4_hom_ι_assoc, torIsoTor'.oneIsoTKE4_hom_ι]
  rw [← Category.assoc, Limits.kernel.lift_ι]
  simp only [Category.assoc]
  rw [torIsoTor'.oneIsoTKP_naturality R M g]

/-- Naturality in `N` of the composite comparison `Tor_1(M, N) ≅ (oneKer M).obj N`. -/
theorem torIsoTor'.oneIsoTKComp_naturality (M : ModuleCat.{u} R)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((Tor (ModuleCat.{u} R) 1).obj M).map g ≫ (torIsoTor'.oneIsoTKComp R M N').hom
      = (torIsoTor'.oneIsoTKComp R M N).hom ≫ (torIsoTor'.oneKer R M).map g := by
  simp only [torIsoTor'.oneIsoTKComp, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (((Tor (ModuleCat.{u} R) 1).obj M).map g),
    torIsoTor'.oneIsoTKE1_naturality]
  simp only [Category.assoc]
  rw [torIsoTor'.oneIsoTKE3_naturality_assoc, torIsoTor'.oneIsoTKE45_naturality]
  simp only [Category.assoc]

/-- Tor-side kernel description: `(Tor C 1).obj M ≅ oneKer M`, natural in `N`. -/
@[ega "IV 11.2.3" "Tor₁(M, special case"]
noncomputable def torIsoTor'.oneIsoTorKer (M : ModuleCat.{u} R) :
    (Tor (ModuleCat.{u} R) 1).obj M ≅ torIsoTor'.oneKer R M :=
  NatIso.ofComponents (fun N ↦ torIsoTor'.oneIsoTKComp R M N)
    (fun g ↦ torIsoTor'.oneIsoTKComp_naturality R M g)

end oneIsoTorKerAux
