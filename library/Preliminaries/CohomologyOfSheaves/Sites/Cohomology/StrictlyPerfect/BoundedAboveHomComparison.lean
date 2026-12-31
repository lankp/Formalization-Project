/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/BoundedAboveHomComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.DerivedCategories.Embedding.StupidTruncHomology
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
import Preliminaries.Tags.StacksAttribute

/-!
# Derived internal Hom from a bounded above complex of finite free modules

Let $(\mathcal C, \mathcal O)$ be a ringed site, $E$ a bounded above complex of direct summands of
finite free $\mathcal O$-modules and $F$ a bounded below complex of $\mathcal O$-modules.  Then
$\mathcal Hom^\bullet(E, F)$ represents $R\mathcal Hom(E, F)$.

In a fixed degree, $\mathcal Hom^\bullet(E, F)$ depends only on a bounded truncation $\sigma^{\geq
k} E$, which is strictly perfect.

## Main results

* `AlgebraicGeometry.RingedSite.homMap_quasiIso_of_boundedAbove_isFiniteFreeSummand`: $\mathcal
  Hom^\bullet(E, -)$ preserves quasi-isomorphisms of complexes which are zero below a common degree.
* `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_isIso_of_boundedAbove`: the comparison
  $\mathcal Hom^\bullet(E, F) \to R\mathcal Hom(E, F)$ is an isomorphism.

## References

* [Stacks Project, Tag 08I5](https://stacks.math.columbia.edu/tag/08I5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

section Degreewise

variable {E E' F :
  CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

/-- Composition with $g : P' \to P$ is a bijection $\mathrm{Hom}(P, Q) \to \mathrm{Hom}(P', Q)$ if
$g$ is an isomorphism or $Q = 0$. -/
private lemma precomp_bijective_of_isIso_or_isZero {A : Type*} [Category A]
    [HasZeroMorphisms A] {P P' Q : A} (g : P' ⟶ P) (h : IsIso g ∨ IsZero Q) :
    Function.Bijective (fun f : P ⟶ Q ↦ g ≫ f) := by
  rcases h with h | h
  · have := h
    exact ⟨fun _ _ he ↦ (cancel_epi g).mp he, fun f ↦ ⟨inv g ≫ f, by simp⟩⟩
  · exact ⟨fun _ _ _ ↦ h.eq_of_tgt _ _, fun f ↦ ⟨0, h.eq_of_tgt _ _⟩⟩

/-- The components of a cochain composed with $e : E' \to E$. -/
private lemma cochainConj_id_v (e : E' ⟶ E) (n : ℤ) (U : X.C)
    (c : Cochain (restrictComplex X E U) (restrictComplex X F U) n) (p q : ℤ) (hpq : p + n = q) :
    (cochainConj X U e.f (𝟙 F.X) c).v p q hpq = (e.f p).over U ≫ c.v p q hpq := by
  rw [cochainConj_v,
    show SheafOfModules.Hom.over ((𝟙 F.X : ∀ q, F.X q ⟶ F.X q) q) U =
      𝟙 ((restrictComplex X F U).X q) from rfl,
    Category.comp_id]

/-- If $e^p$ is an isomorphism or $F^q = 0$, then composition with $e^p|_U$ is a bijection from
$\mathrm{Hom}(E^p|_U, F^q|_U)$ to $\mathrm{Hom}(E'^p|_U, F^q|_U)$. -/
private lemma bijective_over_comp (e : E' ⟶ E) (U : X.C) (p q : ℤ)
    (he : IsIso (e.f p) ∨ IsZero (F.X q)) :
    Function.Bijective (fun f : (restrictComplex X E U).X p ⟶ (restrictComplex X F U).X q ↦
      (e.f p).over U ≫ f) := by
  refine precomp_bijective_of_isIso_or_isZero _ (he.imp (fun h ↦ ?_) fun h ↦ ?_)
  · have := h
    exact inferInstanceAs (IsIso ((SheafOfModules.overFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U).map (e.f p)))
  · exact (SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U).map_isZero h

/-- Let $e : E' \to E$ be a morphism of complexes such that for each $p$ the map $e^p$ is an
isomorphism or $F^{p+n} = 0$. Then composition with $e$ is a bijection on the cochains of degree $n$
over $U$. -/
private lemma bijective_cochainConj_precomp (e : E' ⟶ E) (n : ℤ) (U : X.C)
    (he : ∀ p, IsIso (e.f p) ∨ IsZero (F.X (p + n))) :
    Function.Bijective (fun c : Cochain (restrictComplex X E U) (restrictComplex X F U) n ↦
      cochainConj X U e.f (𝟙 F.X) c) := by
  have hg (p q : ℤ) (hpq : p + n = q) := bijective_over_comp (F := F) X e U p q (hpq ▸ he p)
  refine ⟨fun c c' h ↦ Cochain.ext _ _ fun p q hpq ↦ (hg p q hpq).1 ?_, fun t ↦
    ⟨Cochain.mk fun p q hpq ↦ ((hg p q hpq).2 (t.v p q hpq)).choose,
      Cochain.ext _ _ fun p q hpq ↦ ?_⟩⟩
  · have := congrArg
      (fun z : Cochain (restrictComplex X E' U) (restrictComplex X F U) n ↦ z.v p q hpq) h
    simpa only [cochainConj_id_v] using this
  · rw [cochainConj_id_v, Cochain.mk_v]
    exact ((hg p q hpq).2 (t.v p q hpq)).choose_spec

/-- Let $e : E' \to E$ be a morphism of complexes such that for each $p$ the map $e^p$ is an
isomorphism or $F^{p+n} = 0$. Then $\mathcal Hom^n(E, F) \to \mathcal Hom^n(E', F)$ is an
isomorphism. -/
private lemma isIso_homMap_f_of_isIso_or_isZero (e : E' ⟶ E) (n : ℤ)
    (he : ∀ p, IsIso (e.f p) ∨ IsZero (F.X (p + n))) :
    IsIso ((homMap X e (𝟙 F)).f n) := by
  have hsec : ∀ V : X.Cᵒᵖ, IsIso (((homMap X e (𝟙 F)).f n).val.app V) := by
    rintro ⟨U⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (fun s : ((sheafHomComplex X E F).obj.X n).val.obj (op U) =>
      ((homMap X e (𝟙 F)).f n).val.app (op U) s)
    exact ((sheafHomComplex X E' F).sectionsEquiv U n).symm.bijective.comp
      ((bijective_cochainConj_precomp X e n U he).comp
        ((sheafHomComplex X E F).sectionsEquiv U n).bijective)
  have hpre : IsIso ((PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj).map
      ((SheafOfModules.forget.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map
        ((homMap X e (𝟙 F)).f n))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    have := hsec V
    change IsIso ((forget₂ (ModuleCat _) AddCommGrpCat).map
      (((homMap X e (𝟙 F)).f n).val.app V))
    infer_instance
  have hval : IsIso ((SheafOfModules.forget.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map
      ((homMap X e (𝟙 F)).f n)) :=
    isIso_of_reflects_iso _
      (PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
  exact (SheafOfModules.fullyFaithfulForget
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).isIso_of_isIso_map _

end Degreewise

section StupidTruncation

/-- If $F^p = 0$ for $p < a$ and $k + n + 1 \leq a$, then $\mathcal Hom^\bullet(E, F) \to \mathcal
Hom^\bullet(\sigma^{\geq k} E, F)$ is an isomorphism on cohomology in degree $n$. -/
private lemma quasiIsoAt_homMap_ιStupidTrunc
    (E F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (a k n : ℤ)
    (hF : ∀ p, p < a → IsZero (F.X p)) (hkn : k + n + 1 ≤ a) :
    QuasiIsoAt (homMap X (E.ιStupidTrunc (ComplexShape.embeddingUpIntGE k)) (𝟙 F)) n := by
  have hiso (m : ℤ) (hm : m ≤ n + 1) :
      IsIso ((homMap X (E.ιStupidTrunc (ComplexShape.embeddingUpIntGE k)) (𝟙 F)).f m) := by
    refine isIso_homMap_f_of_isIso_or_isZero X _ m fun p ↦ ?_
    by_cases hp : k ≤ p
    · exact Or.inl (E.isIso_ιStupidTrunc_embeddingUpIntGE_f k p hp)
    · exact Or.inr (hF (p + m) (by lia))
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  let S := (HomologicalComplex.shortComplexFunctor'
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ComplexShape.up ℤ) (n - 1) n (n + 1)).map
    (homMap X (E.ιStupidTrunc (ComplexShape.embeddingUpIntGE k)) (𝟙 F))
  have h₁ : IsIso S.τ₁ := hiso (n - 1) (by lia)
  have h₂ : IsIso S.τ₂ := hiso n (by lia)
  have h₃ : IsIso S.τ₃ := hiso (n + 1) (by lia)
  have hS : IsIso S := ShortComplex.isIso_of_isIso S
  exact inferInstanceAs (ShortComplex.QuasiIso S)

end StupidTruncation

section Main

variable (E F G :
  CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)

/-- If $E$ is zero above $b$, then $\sigma^{\geq k} E$ is strictly perfect, and $\mathcal
Hom^\bullet(\sigma^{\geq k} E, -)$ preserves quasi-isomorphisms. -/
private lemma quasiIso_homMap_id_stupidTrunc (k b : ℤ) (hb : ∀ i, b < i → IsZero (E.X i))
    (hterm : ∀ i, IsFiniteFreeSummand X (E.X i)) (f : F ⟶ G) [QuasiIso f] :
    QuasiIso (homMap X (𝟙 (E.stupidTrunc (ComplexShape.embeddingUpIntGE k))) f) := by
  have hι (i : ℤ) (hi : k ≤ i) :
      (E.stupidTrunc (ComplexShape.embeddingUpIntGE k)).X i ≅ E.X i :=
    haveI := E.isIso_ιStupidTrunc_embeddingUpIntGE_f k i hi
    asIso ((E.ιStupidTrunc (ComplexShape.embeddingUpIntGE k)).f i)
  refine homMap_quasiIso_of_bounded X f (b - k + 1).toNat k _
    (E.isZero_X_stupidTrunc_embeddingUpIntGE k)
    (fun i hi ↦ IsZero.of_iso (hb i (by lia)) (hι i (by lia))) fun i ↦ ?_
  by_cases hi : k ≤ i
  · exact IsFiniteFreeSummand.of_iso X (hι i hi) (hterm i)
  · exact IsFiniteFreeSummand.of_isZero X
      (E.isZero_X_stupidTrunc_embeddingUpIntGE k i (by lia))

/-- If $F$ and $G$ are zero below $a$ and $k + n + 1 \leq a$, then a quasi-isomorphism $F \to G$
induces an isomorphism from $H^n(\mathcal Hom^\bullet(E, F))$ to $H^n(\mathcal Hom^\bullet(E,
G))$. -/
private lemma quasiIsoAt_homMap_of_boundedAbove (a k n b : ℤ)
    (hF : ∀ i, i < a → IsZero (F.X i))
    (hG : ∀ i, i < a → IsZero (G.X i))
    (hb : ∀ i, b < i → IsZero (E.X i))
    (hterm : ∀ i, IsFiniteFreeSummand X (E.X i))
    (hkn : k + n + 1 ≤ a)
    (f : F ⟶ G) [QuasiIso f] :
    QuasiIsoAt (homMap X (𝟙 E) f) n := by
  have := quasiIso_homMap_id_stupidTrunc X E F G k b hb hterm f
  have := quasiIsoAt_homMap_ιStupidTrunc X E F a k n hF hkn
  have := quasiIsoAt_homMap_ιStupidTrunc X E G a k n hG hkn
  have hcomm : homMap X (𝟙 E) f ≫
      homMap X (E.ιStupidTrunc (ComplexShape.embeddingUpIntGE k)) (𝟙 G) =
      homMap X (E.ιStupidTrunc (ComplexShape.embeddingUpIntGE k)) (𝟙 F) ≫
        homMap X (𝟙 (E.stupidTrunc (ComplexShape.embeddingUpIntGE k))) f := by
    rw [homMap_comp, homMap_comp]
    simp
  have hcomp : QuasiIsoAt (homMap X (𝟙 E) f ≫
      homMap X (E.ιStupidTrunc (ComplexShape.embeddingUpIntGE k)) (𝟙 G)) n := by
    rw [hcomm]
    exact quasiIsoAt_comp _ _ n
  exact quasiIsoAt_of_comp_right (homMap X (𝟙 E) f)
    (homMap X (E.ιStupidTrunc (ComplexShape.embeddingUpIntGE k)) (𝟙 G)) n

/-- Let $E$ be a bounded above complex of direct summands of finite free $\mathcal O$-modules, and
$F \to G$ a quasi-isomorphism of complexes which are zero below $a$. Then
$\mathcal Hom^\bullet(E, F) \to \mathcal Hom^\bullet(E, G)$ is a quasi-isomorphism. -/
@[stacks 08I5 "invariance of the internal Hom complex under quasi-isomorphism"]
theorem homMap_quasiIso_of_boundedAbove_isFiniteFreeSummand (a : ℤ)
    (hF : ∀ i, i < a → IsZero (F.X i))
    (hG : ∀ i, i < a → IsZero (G.X i))
    (hE : ∃ b : ℤ, ∀ i, b < i → IsZero (E.X i))
    (hterm : ∀ i, IsFiniteFreeSummand X (E.X i))
    (f : F ⟶ G) [QuasiIso f] :
    QuasiIso (homMap X (𝟙 E) f) := by
  obtain ⟨b, hb⟩ := hE
  exact (quasiIso_iff _).2 fun n ↦
    quasiIsoAt_homMap_of_boundedAbove X E F G a (a - n - 1) n b hF hG hb hterm (by lia) f

variable {F} in
/-- Let $F \to I$ be a quasi-isomorphism to a K-injective complex which $\mathcal Hom^\bullet(E, -)$
sends to a quasi-isomorphism.  Then it does the same with the chosen K-injective resolution of $F$.
-/
private lemma quasiIso_homMap_kInjectiveAugmentation
    {I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective] (v : F ⟶ I) [QuasiIso v] [QuasiIso (homMap X (𝟙 E) v)] :
    QuasiIso (homMap X (𝟙 E) ((kInjectiveAugmentation X).app F)) := by
  have : ((Functor.id (CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)).obj I).IsKInjective :=
    ‹I.IsKInjective›
  have : QuasiIso (homMap X (𝟙 E) ((kInjectiveAugmentation X).app I)) :=
    homMap_quasiIso X ((kInjectiveAugmentation X).app I) (𝟙 E)
  have : QuasiIso ((kInjectiveResolution X).map v) := quasiIso_kInjectiveResolution_map X v
  have : QuasiIso (homMap X (𝟙 E) ((kInjectiveResolution X).map v)) :=
    homMap_quasiIso X ((kInjectiveResolution X).map v) (𝟙 E)
  have h : homMap X (𝟙 E) ((kInjectiveAugmentation X).app F) ≫
      homMap X (𝟙 E) ((kInjectiveResolution X).map v) =
      homMap X (𝟙 E) v ≫ homMap X (𝟙 E) ((kInjectiveAugmentation X).app I) := by
    rw [homMap_comp, homMap_comp]
    exact congrArg _ ((kInjectiveAugmentation X).naturality v).symm
  have : QuasiIso (homMap X (𝟙 E) ((kInjectiveAugmentation X).app F) ≫
      homMap X (𝟙 E) ((kInjectiveResolution X).map v)) := by
    rw [h]
    exact quasiIso_comp _ _
  exact quasiIso_of_comp_right _ (homMap X (𝟙 E) ((kInjectiveResolution X).map v))

variable [HasDerivedCategory.{d} (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
  (D : DerivedInternalHom.{u, d} X)

/-- Let $E$ be a bounded above complex of direct summands of finite free $\mathcal O$-modules, and
$F$ a complex which is zero below $a$. Then $\mathcal Hom^\bullet(E, F) \to R\mathcal Hom(E, F)$ is
an isomorphism. -/
@[stacks 08I5 "representation of derived internal Hom by the ordinary Hom complex"]
theorem strictlyPerfectHomComparison_isIso_of_boundedAbove (a : ℤ)
    (hF : ∀ i, i < a → IsZero (F.X i))
    (hE : ∃ b : ℤ, ∀ i, b < i → IsZero (E.X i))
    (hterm : ∀ i, IsFiniteFreeSummand X (E.X i)) :
    IsIso (strictlyPerfectHomComparison X D E F) := by
  have hGE : F.IsStrictlyGE a :=
    ⟨fun i hi ↦ hF i (by
      simpa only [ComplexShape.notMem_range_embeddingUpIntGE_iff] using hi)⟩
  obtain ⟨R, -, hR⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE a F
  have := hR
  have := CochainComplex.isKInjective_of_injective R.cocomplex a
  have : QuasiIso (homMap X (𝟙 E) R.ι) :=
    homMap_quasiIso_of_boundedAbove_isFiniteFreeSummand X E F R.cocomplex a hF
      (fun i hi ↦ R.cocomplex.isZero_of_isStrictlyGE a i hi) hE hterm R.ι
  exact (strictlyPerfectHomComparison_isIso_iff X D E F).2
    (quasiIso_homMap_kInjectiveAugmentation X E R.ι)

end Main

end AlgebraicGeometry.RingedSite

end
