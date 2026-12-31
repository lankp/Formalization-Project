/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/HomTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PullbackComparison
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.SingleMorphismHomDescent
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EquivariantQuasicoherentPullback.NamedFlattening
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EquivariantQuasicoherentPullback.Reindexing
public import Preliminaries.Categories.Functor.DescentOfMaps
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local

/-!
# Morphisms between pullbacks of modules

Let `M` and `N` be modules on an algebraic space `A`, and `v = g ≫ p` a composition of morphisms to
`A`. The pullback along `g` of a morphism `p^*M ⟶ p^*N` is regarded as a morphism `v^*M ⟶ v^*N`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.homTransport`: the pullback of a morphism
  `p^*M ⟶ p^*N` as a morphism `v^*M ⟶ v^*N`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparisonNatIso`: the comparison of the
  iterated pullback with that along the composition, as a natural isomorphism.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.homTransport_homTransport`: the pullbacks of
  morphisms compose.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.map_comp_canonicalComparison_iff`: compatibility
  with the canonical comparison is equality of the two pullbacks.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.exists_homTransport_eq_of_isPullback`: a morphism
  descends along a surjective étale morphism if its two pullbacks to the fibre product are equal.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A : AlgebraicSpaces B S hS} (M N : Modules.{u, u} B S hS A.1 A.2)

/-- A morphism `g^*p^*M ⟶ g^*p^*N`, regarded as a morphism `v^*M ⟶ v^*N` for `v = g ≫ p`. -/
def homRebase {P T : AlgebraicSpaces B S hS} (g : T ⟶ P) {p : P ⟶ A} {v : T ⟶ A}
    (hv : g ≫ p = v)
    (ψ : (modulePullback B S hS g).obj ((modulePullback B S hS p).obj M) ⟶
      (modulePullback B S hS g).obj ((modulePullback B S hS p).obj N)) :
    (modulePullback B S hS v).obj M ⟶ (modulePullback B S hS v).obj N :=
  (pullbackComparison B S hS g p v hv M).hom ≫ ψ ≫ (pullbackComparison B S hS g p v hv N).inv

/-- The pullback along `g` of a morphism `p^*M ⟶ p^*N`, regarded as a morphism `v^*M ⟶ v^*N` for
`v = g ≫ p`. -/
def homTransport {P T : AlgebraicSpaces B S hS} (g : T ⟶ P) {p : P ⟶ A} {v : T ⟶ A}
    (hv : g ≫ p = v) (ψ : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p).obj N) :
    (modulePullback B S hS v).obj M ⟶ (modulePullback B S hS v).obj N :=
  homRebase M N g hv ((modulePullback B S hS g).map ψ)

variable {M N}

/-- The definition of `homRebase` as a composition. -/
theorem homRebase_def {P T : AlgebraicSpaces B S hS} (g : T ⟶ P) {p : P ⟶ A} {v : T ⟶ A}
    (hv : g ≫ p = v)
    (ψ : (modulePullback B S hS g).obj ((modulePullback B S hS p).obj M) ⟶
      (modulePullback B S hS g).obj ((modulePullback B S hS p).obj N)) :
    homRebase M N g hv ψ =
      (pullbackComparison B S hS g p v hv M).hom ≫ ψ ≫ (pullbackComparison B S hS g p v hv N).inv :=
  rfl

/-- The definition of `homTransport` by `homRebase`. -/
theorem homTransport_def {P T : AlgebraicSpaces B S hS} (g : T ⟶ P) {p : P ⟶ A} {v : T ⟶ A}
    (hv : g ≫ p = v) (ψ : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p).obj N) :
    homTransport M N g hv ψ = homRebase M N g hv ((modulePullback B S hS g).map ψ) :=
  rfl

/-- The map `homRebase` is injective. -/
theorem homRebase_injective {P T : AlgebraicSpaces B S hS} (g : T ⟶ P) {p : P ⟶ A}
    {v : T ⟶ A} (hv : g ≫ p = v) : Function.Injective (homRebase M N g hv) := by
  intro ψ₁ ψ₂ h
  rw [homRebase_def, homRebase_def] at h
  simpa using h

/-- The pullback of the pullback of a morphism `M ⟶ N` is its pullback along the composition. -/
theorem homTransport_map {P T : AlgebraicSpaces B S hS} (g : T ⟶ P) {p : P ⟶ A} {v : T ⟶ A}
    (hv : g ≫ p = v) (χ : M ⟶ N) :
    homTransport M N g hv ((modulePullback B S hS p).map χ) = (modulePullback B S hS v).map χ := by
  rw [homTransport_def, homRebase_def, pullbackComparison_inv_naturality B S hS,
    Iso.hom_inv_id_assoc]

/-- The comparison `pullbackComparison` of `v^*M` with `g^*p^*M` at a factorization `g ≫ p = v`,
written with the comparison `modulePullbackCompIso` of iterated inverse images ([Stacks, Tag 03LU]).
-/
theorem pullbackComparison_hom_eq {P T : AlgebraicSpaces B S hS} (g : T ⟶ P) (p : P ⟶ A)
    {v : T ⟶ A} (hv : g ≫ p = v) (M : Modules.{u, u} B S hS A.1 A.2) :
    (pullbackComparison B S hS g p v hv M).hom =
      eqToHom (congrArg (fun q : T ⟶ A ↦ (modulePullback B S hS q).obj M) hv.symm) ≫
        (modulePullbackCompIso B S hS g p).inv.app M := by
  subst hv
  simp [pullbackComparison]

/-- Conjugating the image of a morphism by two factorizations of the same isomorphisms. -/
private theorem conj_map_eq_of_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X₁ X₂ Y₁ Y₂ : C} {V₁ V₂ Z₁ Z₂ : D} (α : V₁ ≅ F.obj X₁) (β : X₁ ≅ X₂) (γ : Y₁ ≅ Y₂)
    (δ : V₂ ≅ F.obj Y₁) (ε : V₁ ≅ Z₁) (ζ : Z₁ ≅ F.obj X₂) (η : Z₂ ≅ F.obj Y₂) (θ : V₂ ≅ Z₂)
    (ψ : X₂ ⟶ Y₂) (hM : α.hom ≫ F.map β.hom = ε.hom ≫ ζ.hom)
    (hN : F.map γ.inv ≫ δ.inv = η.inv ≫ θ.inv) :
    α.hom ≫ F.map (β.hom ≫ ψ ≫ γ.inv) ≫ δ.inv = ε.hom ≫ (ζ.hom ≫ F.map ψ ≫ η.inv) ≫ θ.inv := by
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hM, hN]

/-- The pullback of a morphism given by `homRebase` is given by `homRebase`. -/
theorem homTransport_homRebase {P T T' : AlgebraicSpaces B S hS} (w : T' ⟶ T) (g : T ⟶ P)
    {p : P ⟶ A} {v : T ⟶ A} (hv : g ≫ p = v) {v' : T' ⟶ A} (hv' : w ≫ v = v') {g' : T' ⟶ P}
    (hw : w ≫ g = g') (hv'' : g' ≫ p = v')
    (ψ : (modulePullback B S hS g).obj ((modulePullback B S hS p).obj M) ⟶
      (modulePullback B S hS g).obj ((modulePullback B S hS p).obj N)) :
    homTransport M N w hv' (homRebase M N g hv ψ) =
      homRebase M N g' hv''
        (homTransport ((modulePullback B S hS p).obj M) ((modulePullback B S hS p).obj N) w hw
          ψ) := by
  subst hw
  have hM := congrArg Iso.hom (pullbackComparison_trans B S hS w g p v hv _ rfl v' hv' hv'' M)
  have hN := congrArg Iso.inv (pullbackComparison_trans B S hS w g p v hv _ rfl v' hv' hv'' N)
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv] at hM hN
  rw [homTransport_def, homTransport_def, homRebase_def, homRebase_def, homRebase_def,
    homRebase_def]
  exact conj_map_eq_of_comp_eq (modulePullback B S hS w) _ _ _ _ _ _ _ _ ψ hM hN

/-- The pullbacks of morphisms between pullbacks compose. -/
theorem homTransport_homTransport {P T T' : AlgebraicSpaces B S hS} (w : T' ⟶ T) (g : T ⟶ P)
    {p : P ⟶ A} {v : T ⟶ A} (hv : g ≫ p = v) {v' : T' ⟶ A} (hv' : w ≫ v = v')
    (hv'' : (w ≫ g) ≫ p = v')
    (ψ : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p).obj N) :
    homTransport M N w hv' (homTransport M N g hv ψ) = homTransport M N (w ≫ g) hv'' ψ := by
  rw [homTransport_def g hv ψ, homTransport_homRebase w g hv hv' rfl hv'', homTransport_map,
    homTransport_def]

/-- The pullbacks of a morphism along equal morphisms are equal. -/
theorem homTransport_congr {P T : AlgebraicSpaces B S hS} {g g' : T ⟶ P} (h : g = g')
    {p : P ⟶ A} {v : T ⟶ A} (hv : g ≫ p = v) (hv' : g' ≫ p = v)
    (ψ : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p).obj N) :
    homTransport M N g hv ψ = homTransport M N g' hv' ψ := by
  subst h
  rfl

/-- The comparisons `pullbackComparison` at a factorization `g ≫ p = v`, as a natural isomorphism
`p^* ⋙ g^* ≅ v^*`. -/
def pullbackComparisonNatIso {P T : AlgebraicSpaces B S hS} (g : T ⟶ P) (p : P ⟶ A)
    (v : T ⟶ A) (hv : g ≫ p = v) :
    modulePullback B S hS p ⋙ modulePullback B S hS g ≅ modulePullback B S hS v :=
  NatIso.ofComponents (fun M ↦ (pullbackComparison B S hS g p v hv M).symm)
    fun χ ↦ pullbackComparison_inv_naturality B S hS g p v hv χ

/-- The component of `pullbackComparisonNatIso` at `M` is the inverse of the comparison isomorphism
`pullbackComparison` at `M`. -/
theorem pullbackComparisonNatIso_hom_app {P T : AlgebraicSpaces B S hS} (g : T ⟶ P)
    (p : P ⟶ A) (v : T ⟶ A) (hv : g ≫ p = v) (M : Modules.{u, u} B S hS A.1 A.2) :
    (pullbackComparisonNatIso g p v hv).hom.app M = (pullbackComparison B S hS g p v hv M).inv :=
  rfl

/-- A morphism `v^*M ⟶ v^*N` descends along the comparison for `v = g ≫ p` if and only if it is the
pullback along `g` of a morphism `p^*M ⟶ p^*N`. -/
theorem descendsAlong_pullbackComparisonNatIso_iff {P T : AlgebraicSpaces B S hS} (g : T ⟶ P)
    (p : P ⟶ A) (v : T ⟶ A) (hv : g ≫ p = v)
    (φ : (modulePullback B S hS v).obj M ⟶ (modulePullback B S hS v).obj N) :
    Functor.DescendsAlong (pullbackComparisonNatIso g p v hv) φ ↔
      ∃ ψ : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p).obj N,
        homTransport M N g hv ψ = φ := by
  refine exists_congr fun ψ ↦ ?_
  rw [pullbackComparisonNatIso_hom_app, pullbackComparisonNatIso_hom_app, homTransport_def,
    homRebase_def]
  exact Iso.eq_inv_comp _

/-- The canonical comparison at a pair of morphisms with equal composites, through the comparisons
`pullbackComparison` at the common composite. -/
theorem canonicalComparison_hom_eq_pullbackComparison {P Y : AlgebraicSpaces B S hS}
    (a b : P ⟶ Y) (u : Y ⟶ A) (hab : a ≫ u = b ≫ u) (M : Modules.{u, u} B S hS A.1 A.2) :
    (canonicalComparison a b u u hab M).hom =
      (pullbackComparison B S hS a u (a ≫ u) rfl M).inv ≫
        (pullbackComparison B S hS b u (a ≫ u) hab.symm M).hom := by
  rewrite [canonicalComparison_eq, pullbackComparison_hom_eq b u hab.symm M,
    pullbackComparison_rfl, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    eqToIso.hom, Iso.symm_inv, Iso.app_hom]
  exact comp₃_congr rfl rfl rfl

/-- Two morphisms commute with the isomorphisms `α⁻¹ ≫ β` and `α'⁻¹ ≫ β'` if and only if their
conjugates by `α`, `α'` and by `β`, `β'` are equal. -/
private theorem conj_eq_iff {C : Type*} [Category* C] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} (α : Z₁ ≅ X₁)
    (β : Z₁ ≅ Y₁) (α' : Z₂ ≅ X₂) (β' : Z₂ ≅ Y₂) (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    f ≫ α'.inv ≫ β'.hom = (α.inv ≫ β.hom) ≫ g ↔ α.hom ≫ f ≫ α'.inv = β.hom ≫ g ≫ β'.inv := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← cancel_mono β'.hom, Category.assoc, Category.assoc, h]
    simp
  · rw [← cancel_epi α.hom, reassoc_of% h]
    simp

/-- A morphism `u^*M ⟶ u^*N` commutes with the canonical comparisons for `a` and `b`, where
`a ≫ u = b ≫ u`, if and only if its pullbacks along `a` and `b` are equal. -/
theorem map_comp_canonicalComparison_iff {P Y : AlgebraicSpaces B S hS} (a b : P ⟶ Y)
    (u : Y ⟶ A) (hab : a ≫ u = b ≫ u)
    (ψ : (modulePullback B S hS u).obj M ⟶ (modulePullback B S hS u).obj N) :
    (modulePullback B S hS a).map ψ ≫ (canonicalComparison a b u u hab N).hom =
        (canonicalComparison a b u u hab M).hom ≫ (modulePullback B S hS b).map ψ ↔
      homTransport M N a rfl ψ = homTransport M N b hab.symm ψ := by
  rw [canonicalComparison_hom_eq_pullbackComparison, canonicalComparison_hom_eq_pullbackComparison,
    homTransport_def, homTransport_def, homRebase_def, homRebase_def]
  exact conj_eq_iff _ _ _ _ _ _

/-- If the pullbacks of a morphism to the fibre product of `u` with itself are equal, then so are
its pullbacks along all `a` and `b` with `a ≫ u = b ≫ u`. -/
theorem homTransport_eq_of_isPullback {R U Y P : AlgebraicSpaces B S hS} {s t : R ⟶ U}
    {u : U ⟶ Y} (hk : IsPullback s.hom t.hom u.hom u.hom) {q : U ⟶ A}
    (ψ : (modulePullback B S hS q).obj M ⟶ (modulePullback B S hS q).obj N) {r : R ⟶ A}
    (hs : s ≫ q = r) (ht : t ≫ q = r) (hst : homTransport M N s hs ψ = homTransport M N t ht ψ)
    (a b : P ⟶ U) (hab : a ≫ u = b ≫ u) (hab' : b ≫ q = a ≫ q) :
    homTransport M N a rfl ψ = homTransport M N b hab' ψ := by
  obtain ⟨h, rfl, rfl⟩ : ∃ h : P ⟶ R, h ≫ s = a ∧ h ≫ t = b :=
    ⟨ObjectProperty.homMk (hk.lift a.hom b.hom (congrArg (fun f ↦ f.hom) hab)),
      ObjectProperty.hom_ext _ (hk.lift_fst _ _ _), ObjectProperty.hom_ext _ (hk.lift_snd _ _ _)⟩
  have h₁ : h ≫ r = (h ≫ s) ≫ q := by rw [← hs, Category.assoc]
  rw [← homTransport_homTransport h s hs h₁ rfl, ← homTransport_homTransport h t ht h₁ hab', hst]

/-- Let `u : U ⟶ Y` be a surjective étale morphism and `q = u ≫ π`. A morphism `q^*M ⟶ q^*N` whose
pullbacks along the two projections of the fibre product of `u` with itself are equal is the
pullback of a morphism `π^*M ⟶ π^*N` ([Stacks, Tag 04W6]). -/
theorem exists_homTransport_eq_of_isPullback {U Y R : AlgebraicSpaces B S hS} (u : U ⟶ Y)
    (hcov : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ u.hom)) {s t : R ⟶ U}
    (hk : IsPullback s.hom t.hom u.hom u.hom) (π : Y ⟶ A) {q : U ⟶ A} (hq : u ≫ π = q)
    (ψ : (modulePullback B S hS q).obj M ⟶ (modulePullback B S hS q).obj N)
    {r : R ⟶ A} (hs : s ≫ q = r) (ht : t ≫ q = r)
    (hst : homTransport M N s hs ψ = homTransport M N t ht ψ) :
    ∃ χ : (modulePullback B S hS π).obj M ⟶ (modulePullback B S hS π).obj N,
      homTransport M N u hq χ = ψ := by
  let ψ₀ := (pullbackComparison B S hS u π q hq M).inv ≫ ψ ≫
    (pullbackComparison B S hS u π q hq N).hom
  have hψ₀ : homRebase M N u hq ψ₀ = ψ := by
    rw [homRebase_def]
    simp [ψ₀]
  obtain ⟨χ, hχ⟩ := exists_modulePullback_map_eq_of_dominated B S hS u (hcov.etale ()) hcov ψ₀
    fun P a b hab ↦ by
      rw [map_comp_canonicalComparison_iff]
      apply homRebase_injective (a ≫ u) (v := a ≫ q) (by rw [Category.assoc, hq])
      rw [← homTransport_homRebase a u hq rfl rfl, ← homTransport_homRebase b u hq
        (by rw [← hq, ← Category.assoc, ← hab, Category.assoc]) hab.symm, hψ₀]
      exact homTransport_eq_of_isPullback hk ψ hs ht hst a b hab _
  exact ⟨χ, by rw [homTransport_def, hχ, hψ₀]⟩

/-- A morphism `π^*M ⟶ π^*N` is determined by its pullback along an étale covering. -/
theorem homTransport_injective {U Y : AlgebraicSpaces B S hS} (u : U ⟶ Y)
    (hcov : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ u.hom)) {π : Y ⟶ A}
    {q : U ⟶ A} (hq : u ≫ π = q) : Function.Injective (homTransport M N u hq) := by
  intro χ₁ χ₂ h
  rw [homTransport_def, homTransport_def] at h
  exact modulePullback_map_injective_of_isEtaleCovering B S hS (fun _ : Unit ↦ U) (fun _ ↦ u)
    hcov χ₁ χ₂ fun _ ↦ homRebase_injective u hq h

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
