module

public import BCHM.Session2.KeelerIteration
public import BCHM.Session2.KeelerGeneric
public import BCHM.Session2.KeelerFrobenius
public import BCHM.Session2.KeelerDevissage

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.Frobenius BCHM.Foundations.Rational

universe u

namespace BCHM.Comparison.Keeler

open Stacks.AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {p : ℕ} [CharP k p]

/-- Frobenius proof of uniform vanishing. Descending induction on the
cohomological degree gives control of the kernel. The generic epimorphism
on each integral support leaves a cokernel controlled by induction on
closed subsets. -/
theorem vanishing (hp : p.Prime) (π : X.S ⟶ W.S)
    (hπ : ProjectiveOver π) (hw : IsAffine W.S) (hx : IsNormal X.S)
    (M : X.S.Modules) [M.IsCoherent] (H : Divisor X) (hH : AmpleCartier π H) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ N : Divisor X, Cartier N → Nef π N →
      IsZero (Hgroup X.S.ringCatSheaf ⊤ 1
        (Stacks.RelativeVeryAmple.tensorModules X.S M (sheaf hx (m • H + N)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsProper π := isProper_of_isProjectiveMorphism _ hπ.1
  have : CompactSpace X.S := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have : IsAffine W.S := hw
  have hc : IsInCharacteristic X.S p := isInCharacteristic_of_over (Over.mk X.toSpec)
  let F := absoluteFrobenius X.S p hc
  have hf : AlgebraicGeometry.IsFinite F := finiteFrobenius X hc
  have : IsInvertibleModule X.S (sheaf hx H) := invertible hx H hH.1
  obtain ⟨e,he⟩ := dimensionBound π
  suffices ∀ a q : ℕ, 0 < q → e < q+a →
      ∀ G : X.S.Modules, G.IsCoherent → Uniform hx π H q G from
    this e 1 one_pos (by omega) M inferInstance
  intro a
  induction a with
  | zero =>
    intro q hq h G hG
    exact Uniform.high hH.1 (he q (by omega))
  | succ a ih =>
    intro q hq h
    refine devissage (Uniform hx π H q)
      (Uniform.zero (IsTerminal.isZero terminalIsTerminal))
      (fun S hs _ _ _ => Uniform.extension hH.1 hs) ?_
    intro Z i hi hz I hI G hG smaller
    have := hG
    have := isQuasicoherent_of_isCoherent G
    rcases generic p hc (sheaf hx H) (lineAmple hx hπ hw hH) i I hI with
      hzero | ⟨n,f,⟨b,rfl⟩,hg⟩
    · exact Uniform.zero hzero
    let e := tensorModulesMapIso X.S (Iso.refl G) (linePow hx hH.1 ((p-1)*b)).symm
    let g := f ≫ e.hom
    have hF : ((Scheme.Modules.pushforward F).obj G).IsCoherent :=
      PushforwardCoherent.pushforward_isCoherent_of_isFinite F G
    have hL : IsInvertibleModule X.S (sheaf hx (((p-1)*b) • H)) :=
      invertible hx _ (cartierNat hH.1 _)
    have hT := coherentTensor G (sheaf hx (((p-1)*b) • H))
    have hkg := kernel_coherent g hF hT
    have : IsInvertibleModule X.S (tensorPowModule X.S (sheaf hx H) (((p-1)*b : ℕ) : ℤ)) :=
      isInvertibleModule_tensorPowModule X.S (sheaf hx H) _
    have hcf := HigherRankIrreducibleDevissage.coherent_cokernel f hF
      (coherentTensor G (tensorPowModule X.S (sheaf hx H) (((p-1)*b : ℕ) : ℤ)))
    have hg' := smaller _ hcf hg
    exact Uniform.step hπ hw hH hq b g
      (ih (q+1) (by omega) (by omega) _ hkg)
      (Uniform.iso (cokernelCompIsIso e.hom f).symm hg')

end BCHM.Comparison.Keeler

end
