module

public import PeakReview.Proofs.BoxExtended.Part039

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7289 leaves, numbered 309431 through 316719 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrllrlrrrllrr : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78de3c0ee1cec79c03c71b8ec6d8367381b68dc399ce1b2d731b41ae636cc074e3c787368ed81ce371e039b8e741ce6e0736e0ec6e70366ce1b39c6873366c36c6c738d6e0d9b8039b4737306d368db1ccdc7000e9bc707635e70ee01adc63674e3435ce70d86dc36366e1cce6d06e36c00
  decide +kernel

theorem pass_llrllrlrrrllr : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.r pass_llrllrlrrrllrl pass_llrllrlrrrllrr

theorem pass_llrllrlrrrll : extended.l.l.r.l.l.r.l.r.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l pass_llrllrlrrrlll pass_llrllrlrrrllr

theorem pass_llrllrlrrrlr : extended.l.l.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b9e0d6c6d1ccdb86e0d9ce36037386cda6d0369b46e3b870e7875ce0f407339c6366c371bb078f0736c36735a0f1b81e4e8e70d6d386da61d3806d69ad0d9b2e4d680dc73c1b4db0d6c6d81ce6d836c6d3606d398dc7a386e360d9a6cc6cd39c68d9b039ad36686d35a6b00
  decide +kernel

theorem pass_llrllrlrrrl : extended.l.l.r.l.l.r.l.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l pass_llrllrlrrrll pass_llrllrlrrrlr

theorem pass_llrllrlrrrr : extended.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b3e1e0f87c1db43dc03cf079b81e36d873c7380f1b6c366ce7006d8d9ce0db1ce366c0e6cc6d8d8dc78dd81cdc07366c36c6d8738dd1e83673800
  decide +kernel

theorem pass_llrllrlrrr : extended.l.l.r.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r pass_llrllrlrrrl pass_llrllrlrrrr

theorem pass_llrllrlrr : extended.l.l.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r pass_llrllrlrrl pass_llrllrlrrr

theorem pass_llrllrlr : extended.l.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r pass_llrllrlrl pass_llrllrlrr

theorem pass_llrllrl : extended.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l pass_llrllrll pass_llrllrlr

theorem pass_llrllrrll : extended.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1abd8539e3a6d06e9d07a3693b1ad396f6820e0d69b363d3a242
  decide +kernel

theorem pass_llrllrrlrl : extended.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1f47ce3c3f041f41fe17c209d63be44e0f583f617b09ec2f61043d4f33c4f1db07c1ed083d60f44fa7c59e2857e2a2853566ce6731cce4793a0e86b36b4b91c1d63ac1d69d35a3d0ec6b36c704dd35a21cab4d566cd98d89b417b1d685763ac28eb509b398d68bd2ad1d610f3670ad35d2820
  decide +kernel

theorem pass_llrllrrlrrlllll : extended.l.l.r.l.l.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d9b0f87c1a6cd1b36393b1cc3788d9bb103b1e9c56a0eb453b31b4ce98763b075b0eb423a6b475c86f381b375a06ab5a6a3ca37541aae5a68e8dd50e961f23d0f5a1ec0d7a3d035c9cb474e5a1acd6359c3b386ce39c701cd69a9d35a0367269ad386b4d68e4eb8781b5a6a7486ab54e56b8d6390db406e4ad5f0b1bc62d76359c11ad3c81d8ce4e5a399c9cb4365b1ad17a2cd8d574d466c359ac0356c6cb6175a2672e4ce931cb2b59c6ce1335aa60
  decide +kernel

theorem pass_llrllrrlrrllllr : extended.l.l.r.l.l.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6cda3a4d9b33661bce0cd9c39720e3669a9b371c371c6c1d9b4436cb670d68d6916bc669a88f2e4a5d524
  decide +kernel

theorem pass_llrllrrlrrllll : extended.l.l.r.l.l.r.r.l.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.r.l.r.r.l.l.l.l pass_llrllrrlrrlllll pass_llrllrrlrrllllr

theorem pass_llrllrrlrrlllr : extended.l.l.r.l.l.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cd9cc78e391e63b1c76303b0dcb4d4e5c9cb41e0dad2ec67261c76a88d9e63a71d8e0ec6ce9c07a986e67272e473393b19c83b06e6725b623a36ab9691c0
  decide +kernel

theorem pass_llrllrrlrrlll : extended.l.l.r.l.l.r.r.l.r.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.r.l.r.r.l.l.l pass_llrllrrlrrllll pass_llrllrrlrrlllr

theorem pass_llrllrrlrrllr : extended.l.l.r.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1d9cec3e0f6c1f00db1b58f1c7276c3e0f87803b361b4d9af103b3e1f07886cd99b3876c3d83d87b03b61db07a3d801d68ecd80db9e473a0e1b2de4b447935a1f61e8789e28d7c59c3ae71e0e0ecc790ecd87c78787c2738cf478074ecd80d74f2303d980
  decide +kernel

theorem pass_llrllrrlrrll : extended.l.l.r.l.l.r.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.r.l.r.r.l.l pass_llrllrrlrrlll pass_llrllrrlrrllr

theorem pass_llrllrrlrrlr : extended.l.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cecd83d683da13a7661c4d9be707ce03bd01b3b85374a36763c3c70b71d38476a81dec2743af14e81ad3b35a1ecd81b1d9ac3d9c0df403d15758a9ae4aea6ad912d656b358908
  decide +kernel

theorem pass_llrllrrlrrl : extended.l.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.r.l.r.r.l pass_llrllrrlrrll pass_llrllrrlrrlr

theorem pass_llrllrrlrrr : extended.l.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6cd8e79ce1e3e0f1f00767c236cd68e7878f073c3c7b001f38f0f843b1d9b1cd87c3c7b03c73d8007be08eb1b7a3a79060f47637b0e9e78f0703fe0b40df4006cdd3a3a741c37a2746d7272d1ae4e6720ec0ef44e1b38dd39723a6b90740fad0f60cf47b061ec2cf458d9b46d38796c35b1b2d9c071ad35a3cc733983c5d68da7401d68d9b1d9b0d69d35a3a7437c0d6f403f45ec26f440ec6cdc87ad603cc6ce61f30763672d83d66c000
  decide +kernel

theorem pass_llrllrrlrr : extended.l.l.r.l.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.r.l.r.r pass_llrllrrlrrl pass_llrllrrlrrr

theorem pass_llrllrrlr : extended.l.l.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.r.l.r pass_llrllrrlrl pass_llrllrrlrr

theorem pass_llrllrrl : extended.l.l.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.r.l pass_llrllrrll pass_llrllrrlr

theorem pass_llrllrrr : extended.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x76d0dac7b0ce7618f68678ec303c76a0d9af387c0e675a3b1d806cec76619b35a3672b50f1d81d3a335a6b4763b004
  decide +kernel

theorem pass_llrllrr : extended.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.r pass_llrllrrl pass_llrllrrr

theorem pass_llrllr : extended.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r pass_llrllrl pass_llrllrr

theorem pass_llrll : extended.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l pass_llrlll pass_llrllr

theorem pass_llrlrlllll : extended.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6f3879c1ce367383c780de4ce71ce39c1cbc700e71b5a36b6079c1cf439cda0f81b4d8d69ac3669b31b32369b1ad3590d9b4e86ce9c1d8eb01ce36b61ba0f23d1e874db0e9ad81f1e80e5a6ce29aba51b638e9365c8e71d26cce900
  decide +kernel

theorem pass_llrlrllllr : extended.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1e70b9c6db0dd81e703ad1d6c1ad36672366c7ad18e3cc603c9738de1b83ce0753b3435a72d1b363b19cc036d86d86ce3670d9c7307a3d0d69b36361ad366c06ce6d0db1b60d6d86d8ec0db39c72686dad06b66c366c73601b2d93994db19b36361b36398e6439c678c78cf186cd69a9d8f0370dad1c36b1e1d8f006d8d8d9c726ce343c786b4d9b0d69b3603b1d876386d8f0db1c1b6c36d8367387361b39c39b00d6cb64d51cacdb1c7272d00
  decide +kernel

theorem pass_llrlrllll : extended.l.l.r.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.r.l.l.l.l pass_llrlrlllll pass_llrlrllllr

theorem pass_llrlrlllrl : extended.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ce3ce17e47c83ce0738ec99d9a3c86cd561b3623974d9b0d0db1ba1b5a3a8d9c359b0e66c4738d731b361ad20792fa38790f4a66ad6c53a80
  decide +kernel

theorem pass_llrlrlllrr : extended.l.l.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6db836ea79039c7c2e4eb476c6873ad340e5c9cea37501df1c2ed8d879c06f25d9a3c8078f0dc6c6ea3686e36371b039c6ed3479c1b53b20dd4f239c01ae4dc71b1b388dc6d86d94e5b3634356a9cb65a0daa6d0dc6e10d6cc738ce646cd8dc6e0d59b2d51ad1b386cd881ce35a6cdc1ad366c0ed730dd03c71b363670d9b1ce0738dccdc1b5b00e566ad9b146cace5a6ce280
  decide +kernel

theorem pass_llrlrlllr : extended.l.l.r.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.r.l.l.l.r pass_llrlrlllrl pass_llrlrlllrr

theorem pass_llrlrlll : extended.l.l.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.r.l.l.l pass_llrlrllll pass_llrlrlllr

theorem pass_llrlrllr : extended.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fce11f9c20f3839c6f3c178ed83ce037c782e71b6c36e701e70079c0
  decide +kernel

theorem pass_llrlrll : extended.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.r.l.l pass_llrlrlll pass_llrlrllr

theorem pass_llrlrlrll : extended.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7c2cf47b063ce178f60f81d68ecd0e9d98763ce00f45e26758eb0eb1d6831e636cdc0e9ada703d1f921d98d9ad3603d87a1eb0f40d99b89ccce7186b4e3753870d69e1cd89a7d0c6acd96358e701d98ecc3b3361d9b003be147c76a15da6c3aad50a0
  decide +kernel

theorem pass_llrlrlrlrl : extended.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x738f385a738f8575a29f1b83ce0fb063ad1e6721d68f5803c77b0a0ec757a28479c2fa3d07c0e71d9b60f383b636c1f1e03ad4796cd075a3b336603b636b41e7076c6d60f8e074e666c8ecce6343a6a9d8d96a01ce3f09e71cd83d3a0eb4d6847ce13ce2791d69a3a806cd8f4dce07d41ce3d09d68ecd60f44766c68ecd839668e6c6d03c7966ccc00
  decide +kernel
