module

public import PeakReview.Proofs.MixM1.Part0054

/-! Mixed root 1, leaves 1079835 through 1099745 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrrrlrlllrrrrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b34d9b0d69b360b66c6ec744dd3886cd3729b04d66cd86b66c16b4da9b0d66cd82369b1bb1d1373886cd8dd8e89b9c41cadb361d9b04d5d9b0ec237386e705b36366c366c6cd8276c3d82d9b1b361b36366c10de70ec26ec7446e70f382d9b1b361b38d9b04ed87b05b36366c366cd8206cd8db26d4366c6d936a0de70ec26ec744763b0d9c6cd86cd9b03c71ce3366cd809bb1c4dca3b1d85ce366c366cd8278e2d9b361ad9b0404
  decide +kernel

theorem part_rlrrllrrrlrlllrrrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_rlrrllrrrlrlllrrrrll part_rlrrllrrrlrlllrrrrlr

theorem part_rlrrllrrrlrlllrrrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d3a2d9b361b366c1365ad8d6c235b31b36616cd8d9b0d9b1b3609b636c2d99b361b36366c10e9d16b66c36cd09b8b6c7611b366c366cd82d9b1b4d86cd8da6c135b1ad85b36366c366c6cd820
  decide +kernel

theorem part_rlrrllrrrlrlllrrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_rlrrllrrrlrlllrrrrl part_rlrrllrrrlrlllrrrrr

theorem part_rlrrllrrrlrlllrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_rlrrllrrrlrlllrrrl part_rlrrllrrrlrlllrrrr

theorem part_rlrrllrrrlrlllrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_rlrrllrrrlrlllrrl part_rlrrllrrrlrlllrrr

theorem part_rlrrllrrrlrlllr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_rlrrllrrrlrlllrl part_rlrrllrrrlrlllrr

theorem part_rlrrllrrrlrlll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_rlrrllrrrlrllll part_rlrrllrrrlrlllr

theorem part_rlrrllrrrlrllrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b4d8d69b4369b1ad35a0d6c9ad1cb69b6135ce21ad4d68d96b635b09ae9d103666d361b36369b41ad368d6c9ad0d69b1ad935a02d69ad1ae7135b21ad35a35d3a26b641ce2d9b361b366c1365b635b08d6cc6b6616cd8d9b0d9b1b3609d3b0b666cd86ccd9b043a745b366c366cd826cb5b1ad9846cd9b0d9b360b66c6cd86cd8d9b04db1b616cd8d9b0d9b1b36081b4da35a6b435a6d1ad35a0d74e89ad91ce2d9b361b366c1365b635b086ba744d7388e9d16cd9b0d9b3609b2d6c6b98404
  decide +kernel

theorem part_rlrrllrrrlrllrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36369b4366c6b4da0d69ad1ae744d6c86b935a35d3a26b640d66cd86ccda6c1b4da35a6b4369b46b4d680b5a6b46b64d686b4d68d6c9ad06cb5b1ad84d74e88db1b616cd8d9b0d9b1b3609ce8b66cd86cd9b04365ad98d6cc26ba6d846d8d6c2d9b1b361b36366c13a745b366c366cd8206d368d69ad0da6d1ad35a0d6c9ad91b2d6c6b6135d3a21ae7135b2365ad98d6cc26ba6d8404
  decide +kernel

theorem part_rlrrllrrrlrllr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_rlrrllrrrlrllrl part_rlrrllrrrlrllrr

theorem part_rlrrllrrrlrll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l (by decide +kernel) part_rlrrllrrrlrlll part_rlrrllrrrlrllr

theorem part_rlrrllrrrlrlrlll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad4d9b1b1b3616cd8d8d9b08d9b2ad9b14366ad951b360d5a9b636366c2db1b1b3611b2b67126cd5ca8c366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b6a6d91b35e321b368d9b046cd8db0d9b0d9b1b361b360d9b1b361b36366c1b36366c366c6cd809b3636c366c2d9b1b61b361366c6cd86cd8d9b05b36366c366c6cd8236715b36326cd8d9b0d9b0b66c6cd86cd841b36366c366c6cd82d9b1b361b36366c136a6aec711b356ce286cda8d9b05b3b196cd8dc2366ae54366c6cd82366c6c6cd86cd8eb0d986cd8d9b0d9b1b360d9b1d1b36381366c6c6cd85b3636366c26cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8cd9b1b360d999b3366082
  decide +kernel

theorem part_rlrrllrrrlrlrllrll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd36a6c359b360b669ab94d86b4d9b04d9b361ad9a16b366c35b3608da9bc646ce5736321b36366c16d4f196d8e23672ad9b14366c6cd826e536a3c65b366c36c2738b5b361d9b04369b1aec64d5d9a3882e9c5b5a3a89cae9c46d3636c2d9b1b361b36139b361b66c16cd8d9b0d69b36086ae536356d8c9b5b0e2d66cd87610435b361b6685ad9b0db3426d68ec2dad1d611b36366c366c6cd82d9b1b361b36366c1366c6cda86cd8d9b05b36366ae50d9b1b36082
  decide +kernel

theorem part_rlrrllrrrlrlrllrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1acd9b0d6cd82d69b361b366c136cc7585ad9b0db342366c6cd86cd8d9b05b4da366bc784366c6cda826cd8d9b0d9b1b360b66c6bcc7613763a21b3637326e9c410db347585ad9b0dad09d3a2eb1d11b36366c366c6cd82d9b1b361b36366c1366c6cd86b4d9b05b36369b50d9b1b36082
  decide +kernel

theorem part_rlrrllrrrlrlrllrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l (by decide +kernel) part_rlrrllrrrlrlrllrll part_rlrrllrrrlrlrllrlr

theorem part_rlrrllrrrlrlrllrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c13669b361ad366c16cd8d9b43669b3608d9b1b361b3616cd8d9b0d9b09b36366c366c6cd82d9b1b361b36366c10d69b361b616cd8d9b0d6c26b366c35b360b59b361ad9b046cd8ad9b19366c6cd86cd85b36366c36c6c20b66c6cd86cd8d9b05b36366c366c6cd826cd8d9b43669b360b66c6cda86cd8d9b046cd8db0d9b0b66c6cd86cd84d9b1b361b36366c16cd8d9b0d9b1b36086b63635b0b66c6d86b6135a6cd86cd9b05ad366c359b3608d9c56cd8c9b36366c366c2d9b1b361b36104
  decide +kernel

theorem part_rlrrllrrrlrlrllr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_rlrrllrrrlrlrllrl part_rlrrllrrrlrlrllrr

theorem part_rlrrllrrrlrlrll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_rlrrllrrrlrlrlll part_rlrrllrrrlrlrllr

theorem part_rlrrllrrrlrlrlrll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlrlrlrlrlll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b356d8c8d9b50d9b1b360b6738ad9b191b361b36366c135ad9b0db09adce1e70478cb66c73613c785b36366c39c6cd821af1935b9c3d8236a732db1b1cd8416d8d9b0db0b66c6cd86cd84e9b361cd9b05b36366c366c6cd82366c65b363926cd8d9b0db1b0b66c6cd86cd8e6c10f15b36326d9b0ec2d9b1b361b3611b366c65b36367082366c6cd86cd8d9b06cd8ea399b1d981b3c65b3639c2366ae54366c6cd8366cd8cb66c64749b363a04
  decide +kernel

theorem part_rlrrllrrrlrlrlrlrllrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cf15b3632366d4366c6cd83672ad9b1466cd8e0f38785b36366c36c6c27a3c2d9b1b361b36366c11cd8d2d9b1b36139b361d366c16cd8d9b0d9b1b360872b66c64f4716cd8d9b0db1b08da9cd8dc2d9b1b36106b636366c366c6cd86cd835b1b361b36366c1b363366c6cd80b66c726cd8d9b06cce6366cc136715b36326cd8d9b0d9b0b66c6cd86cd846cd8cd99b3082
  decide +kernel

theorem part_rlrrllrrrlrlrlrlrllrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ae6d86d84d6b66c36ce08f15b36327b0f0b66c6cd86d8d8435e29ad6d87846ce65b36320d9b1cd85b636366c26d8d9b0db1b360b66c6cd86cd8d9b046ce2b66c64d9b1b361b3616cd8d9b0d9b086ad4ec6c6d85b3636c366c2366cd8ad9b19035b9c3ce09bce1d84763b0b66c6cd8738d9b04e71738d9b0e71b36086b73879c1379c3cc23b1c5b36366c36c6d82738b9c6cd8738d9b041ce366c366cd82d9b1b361b36366c139ad8735b05b36366c366c6cd82366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b19b36366c04e71b361b366c16cd8d9b0d9b1b3609cd6c39ad82d9b1b361b36366c11b36366c366c2d9b1b361b361366c6cd86cd8d9b05b36366c366c6cd8202
  decide +kernel

theorem part_rlrrllrrrlrlrlrlrllr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_rlrrllrrrlrlrlrlrllrl part_rlrrllrrrlrlrlrlrllrr

theorem part_rlrrllrrrlrlrlrlrll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_rlrrllrrrlrlrlrlrlll part_rlrrllrrrlrlrlrlrllr

theorem part_rlrrllrrrlrlrlrlrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b6c9b51adb61e135e70f3821b536a36a6bd87841366c6cd86cd8d9b05b4d8dd8ec26e9c4369b1bb1d84dd3882366c6cda1b36366c1b535e3c2366ae6c50d9b51b3606cd8da6d0d9b1b4da0d79c3cc26ec7611ccb9c6cd8736139973366c366cd821af61c4dd8ec23573632732e66cd8736101366c6cd86cd8d9b05b4da8d9af14366d1b3609b36366c366c6cd82da6d1af31c4dd8ec21b4da37326ec71046cd8d9b0d9b1b360d9b1b361b36366c0d9b1b3686cd8d9b06e535ec388d9ab9b190d9b946cd808
  decide +kernel

theorem part_rlrrllrrrlrlrlrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_rlrrllrrrlrlrlrlrll part_rlrrllrrrlrlrlrlrlr

theorem part_rlrrllrrrlrlrlrlrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cdcc8d9ad4366c6cd82366c6cd86d8d8d9b06cd8d9b0d9b1b360d9b1b361b36366c04d9b1b25b36366c26cd8d9b0d9b1b360b66c6cd86cd8d9b046ae54d9b1b1b3616cd8d8d9b08366c6cd86cd8d85b36366c366c74d826cd5cd8a366c366c6cd82d9ab951b361b36366c11b363670e671cce0d9b1b361b36366c1b363399b1d409b36364b66c6cd84d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361d398eb0e67410
  decide +kernel

theorem part_rlrrllrrrlrlrlrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_rlrrllrrrlrlrlrlrl part_rlrrllrrrlrlrlrlrr

theorem part_rlrrllrrrlrlrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_rlrrllrrrlrlrlrll part_rlrrllrrrlrlrlrlr

theorem part_rlrrllrrrlrlrlrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrllll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6aecd876c135e70ec23c716b636366c27a3c2d9b1b361b38d9b04378c9bb1c46ad53c71738db0db082db361d85b36366c36c6c276c3b60b66c6cd86cd9b046cd8d9c2d9b1b361366c6cd86b6366c16cd8d9b0d9b1b360878cb9b193b4716cd9b0db608d5a9b3636c2db1b1b36104dd8e26e991d38b9c6cd86cd9b04d96cd9b0d6cd821b94da3a716cd9b0db3609ccb6cd8766c105e63b0b66cd86b66c13c716b66c36cd82366c6cd8738d9b05b36366c366c6cd826d8d9b0e6cd82d9b1b361b36366c10e996d9b0ecd09caeb47611b366c35b360b66c6cd86cd8d9b04e6cd86d9b05b36366c366c6cd8208
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrlllr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36376389b94366c6d4da0b66c763a2d6cd86d9a13c716d68eb086cd8e575a3a26ae9c413669b4d86b366c16cd8e574e26e50d69b53608
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrlll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.l (by decide +kernel) part_rlrrllrrrlrlrlrrrllll part_rlrrllrrrlrlrlrrrlllr

theorem part_rlrrllrrrlrlrlrrrllrll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrllrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1bb1d137388d96cd9b0d9b3609ab66cd86b66c10dd8e89ba711b2d9b361b366c1356cd9b0d6cd820db3879c16cd8d9b0d9c6cd8276c3b60b66c6cd86cd9b046ce366c39c6cd8366c6cd86cd8d9b036c6cd86d8d9b06cd8cd9b1b360279c3b0b9c6cd86cd9b04ed1c5b366c35b3608d9b1b361b36366c16cd8d9b0d9b1b3609b6366c369b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrllrlrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6bce1e704dd8ec23b1d1738d9b0e71b3609ce2e71b361ccd9b0435e70f3826ec7611d8e2e71b361ce366c139c5ce366c39c6cd820d9b361ad9b05b36366c366c6cd82736c36d82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86b6366c16cd8d9b0d9b1b36086d9b0ecd82d9b1b361b38d9b04ed876c16cd8d9b0d9b3608d9b1b361b63616cd8d9b0d9b1b09b36366c35b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrllrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_rlrrllrrrlrlrlrrrllrlrl part_rlrrllrrrlrlrlrrrllrlrr

theorem part_rlrrllrrrlrlrlrrrllrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_rlrrllrrrlrlrlrrrllrll part_rlrrllrrrlrlrlrrrllrlr

theorem part_rlrrllrrrlrlrlrrrllrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3635e70ec26ec7610d9b1bb1d1374e20b763b09ba711b66c3ce0b66c6cd8738d9b04ed87685ce366c366cd821ba64da8f387616cd9b0d6cd8278e2d9b361b66c104d9b1b9c4da86cd8da9b416e5363b1d16cd9b0db3609ce2d6cd875a10d9b1cadb347584d5d63a208
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrllr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_rlrrllrrrlrlrlrrrllrl part_rlrrllrrrlrlrlrrrllrr

theorem part_rlrrllrrrlrlrlrrrll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_rlrrllrrrlrlrlrrrlll part_rlrrllrrrlrlrlrrrllr

theorem part_rlrrllrrrlrlrlrrrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd9c366cd82d9b1b361b36369b04d6c6b616cd8d9b0d9b1b3608d9b1b361b36366c16d368dd8ec26e9c4369b46ec761374e209b3366c3666cd82d9b1b64da1b3636c9b410d9b361b366c16cd8da6c3669b3609ad8d730b5a6cd86b366c11b36366c366c6cd82da9b46bce1e13763b086d4da378c9aec7841366c6cd86cd8d9b05b3637389b64366c6e7136c820
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_rlrrllrrrlrlrlrrrll part_rlrrllrrrlrlrlrrrlr

theorem part_rlrrllrrrlrlrlrrrrll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b50d9b1b360b66e51b361b36366c1366c6bb1c4d79c3b086cd8da9b9416ec64dcc8ec65b363276c3c2d9b361b366c10d9b1b395d8c82366c6cd86cd8d9b05b36366c366c6cd826cd5b63c2366ae54366c6cd82d9b632d9b1c91b36a1b36366c10
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd973632366d4366c6cd82d9b38ad9b191b361b36366c139973366c39b09b2d9b361b366c11e32d9b1b36136d87b05b36366c366c6cd821ab6c64d96cd9b0db608da9e38b6c6c6cd8416cd8d9b0d9b0b66c6cd86cd84db1b361b6366c16cd8d9b0d9b1b3608d9b196cd8d9c26cd8d9b0d9b1b0b66c6cd86cd8db043715b36326d366c36c2d9b1b361b63611b366c725b36366c208
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrrlrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1bb464dd8e2365cd8c9ccb9c6cd8736c10da6e51b356d8c82ec716d36c36c2768e2d9b361b66c11b362b66c64db1b361cd85b36366c36c6c21ad4e56d6c3c2366d8cb66c6413729b46cb66cd86d9b04d6d9c3ce086cd8d5b66c3b609aecd876105d32db361d9b04e5766c3cc2366cd86b66c16cd8d9b0d9b1b3609cd9b0db360b66c6cd86cd8d9b0435d9c3b09bb1d11ad9b0ec2d9b1b361b636136b61db05b36366c366cd8208
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_rlrrllrrrlrlrlrrrrlrl part_rlrrllrrrlrlrlrrrrlrr

theorem part_rlrrllrrrlrlrlrrrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_rlrrllrrrlrlrlrrrrll part_rlrrllrrrlrlrlrrrrlr

theorem part_rlrrllrrrlrlrlrrrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82da6c6e64dce21b3636a6e6413666cd86ce366c16cd8da9b4366c6d93682366c6cda1b36366c16d4dcc8d9aec50d9b51b3609b36366c366c6cd82dcc9b646b738784d79c3ce086d936c8d78a6bce1e104366c6cd86cd8d9b05b36366d4366c6cd826cd8d9b0d9b1b360b66c6e64da86cd8d9b411b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b53732366bc64366d46cd820
  decide +kernel

theorem part_rlrrllrrrlrlrlrrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_rlrrllrrrlrlrlrrrrl part_rlrrllrrrlrlrlrrrrr

theorem part_rlrrllrrrlrlrlrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_rlrrllrrrlrlrlrrrl part_rlrrllrrrlrlrlrrrr

theorem part_rlrrllrrrlrlrlrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_rlrrllrrrlrlrlrrl part_rlrrllrrrlrlrlrrr

theorem part_rlrrllrrrlrlrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_rlrrllrrrlrlrlrl part_rlrrllrrrlrlrlrr

theorem part_rlrrllrrrlrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_rlrrllrrrlrlrll part_rlrrllrrrlrlrlr

theorem part_rlrrllrrrlrlrrll : start.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b5356ce2366adb190d9ad46cd83572a6d36c36c2d9b1b361b3611b36715b36321b356ca8d9b035d3a26b646cb5b361b61396d8db086b9935b88d5b326cb5b1b841b3670d9b360b66c6cd86cd8d9b04db1b616cd8d9b0d9b1b3608d9b1b361b3616cd8d9b0db1b09b3366c3666cd82d9b1b361b36366c10d9b61b85b36366c366c26b635cc2d9b1b361b36366c11b362b66c64d9b1b361b4d85b36366c366c6c202
  decide +kernel

theorem part_rlrrllrrrlrlrrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad935a356d8e26b9c435b26b646b64d74e20b6c6d85b3366c366c6cd8273a2d9b361b366c11ccd6c39b0b66c6cd86cd8d84d6cc6b6616cd8d9b0d9b1b36086e38b669b361b613a745ad9b0d6cd08db15b36326cd9b0db0b66c6cd86cd8d84135a6b46b64d686b4d68d6c9ad05b2db1ad84d74e88e9b616ccd9b0d99b3609ce2d9b31b36704365b63ac272e9c46d8d6c2d9b1b361b36366c13a745b366c366cd8208
  decide +kernel

theorem part_rlrrllrrrlrlrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_rlrrllrrrlrlrrll part_rlrrllrrrlrlrrlr

theorem part_rlrrllrrrlrlrrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2db1ad84d74e88e65b335b0e6c2738b66cd86cd9b04356e389ae9d11ab54e65b36c36c20dc66cd86d38d6c16cd8d9b0d9b1b3609b366c366cd82d9b1b361b36366c11ad8d8d8d9b0b66c6d86cd84d9b1b361b36366c16cd8d9b0d9b1b36086d36370b66c6c6cd84d9b361b35b05b36366c366c6cd82356ca9ad8db0d9b0b66c6cd86cd840d6c9ad1b2db1b6135d3a21adc4d72365ae635b309ae9d106d8db0b66c6cd86cd8d9b04e9d16cd9b0d9b3608d99b361b3366c16cd8d9b0d9b1b3609b366c366cd82d9b1b361b36366c10d6c6b6616cd8d9b0d9b1b3609d3a2d99b361b3366c11b36366c366c6cd82d9b1b361b36366c1366cd86cd9b05b36366c366c6cd8202
  decide +kernel

theorem part_rlrrllrrrlrlrrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a35ce26b6435a6b46ba744d6c839c5b366c366cd826cb6c6b611ad98d6cc2d9b1b361b36366c13a6d85b3366c3666cd821d3a2d9b361b366c1365ad8d6cc2366cd86cd9b05b36366c366c6cd826d8d6c2d9b1b361b36366c1035a6d1ad35a1ad368d69ad06ba744d6c8e716cd9c366cd826cb6c6b610d74e89ae711d3a2d9b361b366c1365ad8d6c202
  decide +kernel

theorem part_rlrrllrrrlrlrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_rlrrllrrrlrlrrrl part_rlrrllrrrlrlrrrr

theorem part_rlrrllrrrlrlrr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_rlrrllrrrlrlrrl part_rlrrllrrrlrlrrr

theorem part_rlrrllrrrlrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.r (by decide +kernel) part_rlrrllrrrlrlrl part_rlrrllrrrlrlrr

theorem part_rlrrllrrrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l (by decide +kernel) part_rlrrllrrrlrll part_rlrrllrrrlrlr

theorem part_rlrrllrrrlrrl : start.r.l.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d3a2dac744e7174e2366cd1b366c16cd8d69b43669ad36826b635b0b59b361acd9b043a7174e272b51b366c366d360b5a6b4d686cd9b04d6c6d85ad9b0dad0836b1d174e274e2e51b36365d3a26b990d9a6b94d682d9a758e8b6b4744e9c5d3886b4e65d326b04d69ad35a1acd9b05ad35729b0d6cd08732d4d5359ad361ad9b05ad66c36b426b668dad0b6b475840
  decide +kernel

theorem part_rlrrllrrrlrrrll : start.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d68e8ba713a7173235a6b46d9a3ac2d6cd86d9a13ac745b5a3a21b363a745d63a2732e9c416acd8d6cd86d9a16b66c36cd09b5a3b0b6b4758435a758e8bad1d13a7174e209b34e65d389ad435a6b535a0b5a74e2e9c4e57286ad5a9ac10
  decide +kernel

theorem part_rlrrllrrrlrrrlr : start.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd69b0d6cd0b5acd1b5a135b346d616d68e88e9d1758e89ccba711b366c359b360b66c6e64da86cd36a6d04d6cc6b6616cd369b0d66cd821cae9935a8d66cd86b66c16b4da6c359b3609ad98eb42d6cd86d9a105b5a3b0b6b47584e9c5d3a2366c6aeb476135d3886cd8dd389b505b3636cd1d85ad9b0db342763a2dad1d44366c74e2eb1d139974c826cd3729b435a6cd82d9b1d32e9c4d5ca1ad359b043a7174e26ae51b34da9b0d66cd82d9a6ad4d86b4d9b04d9b361ad9a16b366c35b34209ad4d68da6d85ad9b0d6cd09ce2dac758435a6c763a2dad1d84e65d3882e5729ac6b366c35b360b5a6cd86b66c135b346d616b66c36b421b34dad1d616b668eb4274e8bac74410
  decide +kernel

theorem part_rlrrllrrrlrrrl : start.r.l.r.r.l.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.r.r.l (by decide +kernel) part_rlrrllrrrlrrrll part_rlrrllrrrlrrrlr
