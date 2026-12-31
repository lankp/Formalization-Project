/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/KInjective/Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Preliminaries.Injectives.KInjective.AcyclicSubobjects
public import Preliminaries.Injectives.KInjective.SmallAcyclicComplexes

/-!
# K-injectivity from small acyclic complexes

Let `C` be a Grothendieck abelian category. The size of an object is the cardinality of its set of
subobjects.

## Main results

* `DCAG.Injectives.isKInjective_of_small_boundedAbove_acyclic`: a complex of injective objects is
  K-injective if every morphism to it from a bounded above acyclic complex with terms of size at
  most `acyclicComplexSizeBound C` is null-homotopic.

## References

* [Stacks Project, Tag 079L](https://stacks.math.columbia.edu/tag/079L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe w v u

namespace DCAG.Injectives

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Extension of a null-homotopy along a short exact sequence -/

/-- A cochain with values in a complex of injective objects extends along a monomorphism of
complexes. -/
private lemma exists_ofHom_comp_eq {K L I : CochainComplex C ℤ} (f : K ⟶ L) [Mono f]
    (hI : ∀ n, Injective (I.X n)) {n : ℤ} (z : Cochain K I n) :
    ∃ z' : Cochain L I n, (Cochain.ofHom f).comp z' (zero_add n) = z := by
  have (p : ℤ) : Mono (f.f p) := (HomologicalComplex.eval C (ComplexShape.up ℤ) p).map_mono f
  exact ⟨Cochain.mk fun p q hpq ↦ Injective.factorThru (z.v p q hpq) (f.f p), by ext; simp⟩

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be exact, `I` a complex of injective objects to which every morphism
from `X₃` is null-homotopic, and `f : X₂ ⟶ I`. A null-homotopy of the restriction of `f` to `X₁`
extends to a null-homotopy of `f`. -/
private lemma exists_extension_of_shortExact {I : CochainComplex C ℤ}
    {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (hI : ∀ n, Injective (I.X n))
    (hX₃ : ∀ g : S.X₃ ⟶ I, Nonempty (Homotopy g 0)) (f : S.X₂ ⟶ I)
    (z₁ : Cochain S.X₁ I (-1)) (hz₁ : δ (-1) 0 z₁ = Cochain.ofHom (S.f ≫ f)) :
    ∃ z : Cochain S.X₂ I (-1), δ (-1) 0 z = Cochain.ofHom f ∧
      (Cochain.ofHom S.f).comp z (zero_add (-1)) = z₁ := by
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨y, hy⟩ := exists_ofHom_comp_eq S.f hI z₁
  let d : S.X₂ ⟶ I := Cocycle.homOf (Cocycle.mk (Cochain.ofHom f - δ (-1) 0 y) 1 (zero_add 1)
    (by rw [δ_sub, δ_ofHom, δ_δ, sub_zero]))
  have hd : Cochain.ofHom d = Cochain.ofHom f - δ (-1) 0 y := by simp [d]
  have hSd : S.f ≫ d = 0 := Cochain.ofHom_injective (by
    rw [Cochain.ofHom_comp, hd, Cochain.comp_sub, ← Cochain.ofHom_comp, ← δ_ofHom_comp, hy, hz₁,
      sub_self, Cochain.ofHom_zero])
  obtain ⟨H⟩ := hX₃ (hS.exact.desc d hSd)
  refine ⟨y + (Cochain.ofHom S.g).comp (Cochain.ofHomotopy H) (zero_add (-1)), ?_, ?_⟩
  · rw [δ_add, δ_ofHom_comp, δ_ofHomotopy, Cochain.ofHom_zero, sub_zero, ← Cochain.ofHom_comp,
      hS.exact.g_desc, hd, add_sub_cancel]
  · rw [Cochain.comp_add, hy, ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
      S.zero, Cochain.ofHom_zero, Cochain.zero_comp, add_zero]

/-! ### Null-homotopies on a colimit -/

/-- Compatible cochains on the terms of a diagram of complexes come from a cochain on its colimit.
-/
private lemma exists_cochain_of_isColimit.{t, q} {J : Type t} [Category.{q} J]
    [HasColimitsOfShape J C] {D : J ⥤ CochainComplex C ℤ} {c : Cocone D} (hc : IsColimit c)
    {I : CochainComplex C ℤ} {n : ℤ} (s : ∀ j, Cochain (D.obj j) I n)
    (hs : ∀ ⦃i j⦄ (f : i ⟶ j), (Cochain.ofHom (D.map f)).comp (s j) (zero_add n) = s i) :
    ∃ z : Cochain c.pt I n, ∀ j, (Cochain.ofHom (c.ι.app j)).comp z (zero_add n) = s j := by
  let ev (p : ℤ) := HomologicalComplex.eval C (ComplexShape.up ℤ) p
  let cp (p q : ℤ) (hpq : p + n = q) : Cocone (D ⋙ ev p) :=
    { pt := I.X q
      ι := { app j := (s j).v p q hpq
             naturality i j f := by simp [ev, ← hs f] } }
  refine ⟨Cochain.mk fun p q hpq ↦ (isColimitOfPreserves (ev p) hc).desc (cp p q hpq), fun j ↦ ?_⟩
  ext p q hpq
  simpa [ev, cp] using (isColimitOfPreserves (ev p) hc).fac (cp p q hpq) j

/-- Two cochains on a colimit of complexes are equal if they agree on the terms of the diagram. -/
private lemma cochain_ext_of_isColimit.{t, q} {J : Type t} [Category.{q} J]
    [HasColimitsOfShape J C] {D : J ⥤ CochainComplex C ℤ} {c : Cocone D} (hc : IsColimit c)
    {I : CochainComplex C ℤ} {n : ℤ} {z z' : Cochain c.pt I n}
    (h : ∀ j, (Cochain.ofHom (c.ι.app j)).comp z (zero_add n) =
      (Cochain.ofHom (c.ι.app j)).comp z' (zero_add n)) : z = z' := by
  ext p q hpq
  refine (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.up ℤ) p) hc).hom_ext
    fun j ↦ ?_
  simpa using Cochain.congr_v (h j) p q hpq

/-! ### Null-homotopies on acyclic subcomplexes -/

/-- An acyclic subcomplex of `M` with a null-homotopy of the restriction of `f` to it. -/
private structure PartialNullHomotopy {M I : CochainComplex C ℤ} (f : M ⟶ I) where
  /-- The subcomplex. -/
  S : Subobject M
  acyclic : (S : CochainComplex C ℤ).Acyclic
  /-- The null-homotopy, as a cochain. -/
  z : Cochain (S : CochainComplex C ℤ) I (-1)
  δ_z : δ (-1) 0 z = Cochain.ofHom (S.arrow ≫ f)

namespace PartialNullHomotopy

variable {M I : CochainComplex C ℤ} {f : M ⟶ I}

/-- One is at most another if it is its restriction to a smaller subcomplex. -/
private instance : Preorder (PartialNullHomotopy f) where
  le a b := ∃ h : a.S ≤ b.S,
    (Cochain.ofHom (Subobject.ofLE a.S b.S h)).comp b.z (zero_add (-1)) = a.z
  le_refl a := ⟨le_rfl, by simp [Subobject.ofLE_refl]⟩
  le_trans := by
    rintro a b c ⟨hab, habz⟩ ⟨hbc, hbcz⟩
    refine ⟨hab.trans hbc, ?_⟩
    rw [← Subobject.ofLE_comp_ofLE a.S b.S c.S hab hbc, Cochain.ofHom_comp,
      Cochain.comp_assoc_of_first_is_zero_cochain, hbcz, habz]

private lemma eq_of_le {a b : PartialNullHomotopy f} (h : a ≤ b) (hS : a.S = b.S) : a = b := by
  obtain ⟨hab, habz⟩ := h
  cases a
  cases b
  cases hS
  simpa [Subobject.ofLE_refl, eq_comm] using habz

/-- On a chain the subcomplex determines the null-homotopy. -/
private lemma injective_S_of_isChain {c : Set (PartialNullHomotopy f)}
    (hc : IsChain (· ≤ ·) c) : Function.Injective fun a : c ↦ a.1.S := fun a b h ↦
  Subtype.ext <| (hc.total a.2 b.2).elim (eq_of_le · h) fun h' ↦ (eq_of_le h' h.symm).symm

end PartialNullHomotopy

variable [IsGrothendieckAbelian.{w} C]

/-- The supremum of a directed family of subobjects is its colimit. -/
private lemma nonempty_isColimit_iSup {D : Type*} [Category.{v} D] [Abelian D]
    [IsGrothendieckAbelian.{w} D] {M : D} {J : Type w} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {G : J → Subobject M} (hG : Monotone G) :
    Nonempty (IsColimit (Subobject.underlying.mapCocone
      { pt := ⨆ j, G j, ι := { app j := (le_iSup G j).hom } : Cocone hG.functor })) := by
  let c : Cocone hG.functor := { pt := ⨆ j, G j, ι := { app j := (le_iSup G j).hom } }
  have : Mono ((Subobject.representative ⋙ MonoOver.forget M).mapCocone c).pt.hom :=
    inferInstanceAs (Mono (⨆ j, G j).arrow)
  refine ⟨IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup
    (hG.functor ⋙ Subobject.representative)
    ((Subobject.representative ⋙ MonoOver.forget M).mapCocone c) ?_⟩
  change Subobject.mk (⨆ j, G j).arrow = ⨆ j, Subobject.mk (G j).arrow
  simp only [Subobject.mk_arrow]

/-- A nonempty chain has an upper bound. -/
private lemma PartialNullHomotopy.exists_forall_le {M I : CochainComplex C ℤ} {f : M ⟶ I}
    {c : Set (PartialNullHomotopy f)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    ∃ b : PartialNullHomotopy f, ∀ a ∈ c, a ≤ b := by
  have : Small.{w} c := small_of_injective (injective_S_of_isChain hc)
  let e := (orderIsoShrink.{w} c).symm
  have : Nonempty (Shrink.{w} c) := (equivShrink c).symm.nonempty_congr.2 hne.to_subtype
  have : IsDirectedOrder (Shrink.{w} c) := ⟨fun x y ↦ (hc.total (e x).2 (e y).2).elim
    (fun h ↦ ⟨y, e.le_iff_le.1 h, le_rfl⟩) fun h ↦ ⟨x, le_rfl, e.le_iff_le.1 h⟩⟩
  let G (j : Shrink.{w} c) : Subobject M := (e j).1.S
  have hG : Monotone G := fun i j h ↦ (e.monotone h).1
  obtain ⟨hcol⟩ := nonempty_isColimit_iSup hG
  obtain ⟨z, hz⟩ := exists_cochain_of_isColimit hcol (fun j ↦ (e j).1.z)
    fun i j g ↦ (e.monotone (leOfHom g)).2
  refine ⟨⟨⨆ j, G j, acyclic_of_filtered_colimit _ _ hcol fun j ↦ (e j).1.acyclic, z,
    cochain_ext_of_isColimit hcol fun j ↦ ?_⟩, fun a ha ↦ ?_⟩
  · rw [← δ_ofHom_comp, hz, (e j).1.δ_z, ← Cochain.ofHom_comp]
    exact congrArg Cochain.ofHom (Subobject.ofLE_arrow_assoc (le_iSup G j) f).symm
  · obtain ⟨j, hj⟩ := e.surjective ⟨a, ha⟩
    obtain rfl : (e j).1 = a := congrArg Subtype.val hj
    exact ⟨le_iSup G j, hz j⟩

/-- A proper acyclic subcomplex `S` of an acyclic complex `M` lies in a strictly larger one `E` such
that `E / S` is acyclic, bounded above and has terms of bounded size. -/
private lemma exists_small_subobject_extension {M : CochainComplex C ℤ} (hM : M.Acyclic)
    {S : Subobject M} (hS : (S : CochainComplex C ℤ).Acyclic) (htop : S ≠ ⊤) :
    ∃ (E : Subobject M) (h : S < E) (N : CochainComplex C ℤ) (p : (E : CochainComplex C ℤ) ⟶ N)
      (w : Subobject.ofLE S E h.le ≫ p = 0), (ShortComplex.mk _ p w).ShortExact ∧ N.Acyclic ∧
        (∃ a : ℤ, ∀ n : ℤ, a < n → IsZero (N.X n)) ∧
        ∀ n : ℤ, Cardinal.mk (Shrink.{w} (Subobject (N.X n))) ≤ acyclicComplexSizeBound C := by
  have hQ : (cokernel S.arrow).Acyclic := acyclic_right_of_shortExact (ShortComplex.mk S.arrow _
    (cokernel.condition _)) (.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance) hS hM
  have hQ₀ : ¬ IsZero (cokernel S.arrow) := fun h ↦ htop <| by
    have := (Preadditive.epi_iff_isZero_cokernel S.arrow).2 h
    exact (Subobject.isIso_arrow_iff_eq_top S).1 (isIso_of_mono_of_epi _)
  obtain ⟨N, f, _, hN₀, hN, hbdd, hsize⟩ := exists_small_boundedAbove_acyclic_subcomplex _ hQ hQ₀
  let E := (Subobject.pullback (cokernel.π S.arrow)).obj (Subobject.mk f)
  obtain ⟨s, hs, hsπ, hseq⟩ := pullbackPreimage_shortExact S.arrow (Subobject.mk f)
  let p : (E : CochainComplex C ℤ) ⟶ N :=
    Subobject.pullbackπ (cokernel.π S.arrow) (Subobject.mk f) ≫ (Subobject.underlyingIso f).hom
  have hle : S ≤ E :=
    subobject_le_pullback_of_comp_zero_subobject _ S _ (cokernel.condition _)
  obtain rfl : s = Subobject.ofLE S E hle := (cancel_mono E.arrow).1
    (hs.trans (Subobject.ofLE_arrow hle).symm)
  have w : Subobject.ofLE S E hle ≫ p = 0 := by rw [← Category.assoc, hsπ, zero_comp]
  let e : ShortComplex.mk _ _ hsπ ≅ ShortComplex.mk _ p w :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Subobject.underlyingIso f)
  have hp : (ShortComplex.mk _ p w).ShortExact := ShortComplex.shortExact_of_iso e hseq
  refine ⟨E, lt_of_le_not_ge hle fun h ↦ hN₀ ?_, N, p, w, hp, hN, hbdd, hsize⟩
  have := hp.epi_g
  refine IsZero.of_epi_eq_zero p ?_
  rw [← Category.id_comp p, ← Subobject.ofLE_refl, ← Subobject.ofLE_comp_ofLE E S E h hle,
    Category.assoc, w, comp_zero]

/-- Let `I` be a complex of injective objects. If every morphism to `I` from a bounded above acyclic
complex with terms of size at most `acyclicComplexSizeBound C` is null-homotopic, then `I` is
K-injective. -/
@[stacks 079L]
theorem isKInjective_of_small_boundedAbove_acyclic (I : CochainComplex C ℤ)
    (hI : ∀ n : ℤ, Injective (I.X n))
    (hvanish : ∀ (M : CochainComplex C ℤ), M.Acyclic →
      (∃ a : ℤ, ∀ n : ℤ, a < n → IsZero (M.X n)) →
      (∀ n : ℤ, Cardinal.mk (Shrink.{w} (Subobject (M.X n))) ≤
        acyclicComplexSizeBound (C := C)) →
      ∀ f : M ⟶ I, Nonempty (Homotopy f 0)) :
    I.IsKInjective where
  nonempty_homotopy_zero {M} f hM := by
    have hbot : IsZero ((⊥ : Subobject M) : CochainComplex C ℤ) :=
      (isZero_zero _).of_iso Subobject.botCoeIsoZero
    have : Nonempty (PartialNullHomotopy f) := ⟨⟨⊥, fun n ↦ ShortComplex.exact_of_isZero_X₂ _
      ((HomologicalComplex.eval C _ n).map_isZero hbot), 0, by simp⟩⟩
    obtain ⟨P, hP⟩ := zorn_le_nonempty (α := PartialNullHomotopy f) fun c hc hne ↦
      PartialNullHomotopy.exists_forall_le hc hne
    have htop : P.S = ⊤ := by
      by_contra htop
      obtain ⟨E, h, N, p, w, hp, hN, hbdd, hsize⟩ :=
        exists_small_subobject_extension hM P.acyclic htop
      obtain ⟨z, hz, hzP⟩ := exists_extension_of_shortExact hp hI (hvanish N hN hbdd hsize)
        (E.arrow ≫ f) P.z (by rw [P.δ_z, Subobject.ofLE_arrow_assoc])
      let Q : PartialNullHomotopy f := ⟨E, hp.acyclic_X₂ P.acyclic hN, z, hz⟩
      exact h.not_ge (hP (b := Q) ⟨h.le, hzP⟩).1
    have := (Subobject.isIso_arrow_iff_eq_top P.S).2 htop
    refine ⟨(Cochain.equivHomotopy f 0).symm
      ⟨(Cochain.ofHom (inv P.S.arrow)).comp P.z (zero_add (-1)), ?_⟩⟩
    rw [δ_ofHom_comp, P.δ_z, ← Cochain.ofHom_comp, IsIso.inv_hom_id_assoc,
      Cochain.ofHom_zero, add_zero]

end DCAG.Injectives
