module

public import PeakReview.Proofs.MixM4.Part0050

/-! Mixed root 4, leaves 1001944 through 1021253 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrllrrrrrrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ce66c6366cdb61b80d9b1ad839c6ba91b8da1d9b0e9c6c0d6c66b98d63669b341ad9b1ccd86b606cd8d8dad8d60d9cce370d66b406d62e669b363684e67316b366366ce1b3608d69ac6d97226d3a3a6369d1d38399b310d7526d8b669b3611b4d6ce1ac6d6880d96a6cd8b6711b1bc8d9b16b36390d686cd96a36371aad51b06ace65a2d9b362d1366b45b356886cd8b66c4d9b16cd88cd9b16cd89ad35a2dc6c46cd839c5b389ccb9c466cd8b66c4d9b16cd88d839c5a6d38b45ad4d68cdc4d66ad45ce226ad39968b69b19b26b5368b9b11036c6d874e1ce390
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrlrll part_llrlrrrlrrlrrllrrrrrrrrlrlr

theorem part_llrlrrrlrrlrrllrrrrrrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d4cdad1b50da366c732d35d303699cccd671b0da0d6d686b6c4733a706d4d5a6cb50d9b11b4cdac74368db386c73336717300d731749b8b91b4cd8da5a1ce370cd9b18e785d36c236674d871b6386ccd66c2dac40d9b0d9b1736c274cd35cc391cccd9968d9b13a6acd6a06d35b30b5ccc6b3635a6b41366c5d35ac235cc9ad1cda2733369c68d9b1072ce58e6d859b4b0d966e2c6d635ad0b4da6b585a068
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad9b435a39b2d365a0dac71ad68dac1ad35a0e669b363986d9c3986e4da669b2e60376546b5b435a366b446cd8d9c36c3b4d83699b63686b6743580d69ad1ad35a1ad35a35a6b416e8db426b4d68d66b0d66b46b4d68339ad1d35a846b4d68d98d9ad1b360cd6a6b1ad4d684d99acd635a1c6cd3569b3086ad9ad0d68cdad1b1365acd686ad6c466b56a35ad22366b46cd86cd8d9b06c6b535b0d69b3609ad35a359ac359ad1b4da0dc356a6b361ab58d9ad040d9d31ae983696d35a6c6cb446cd8b69acd9846b3636b3583a669b4e8e61b3621b6cb648db16d359ac2371ad9c363641ce2ce9b458d6b51ad6a169cb568da5ab50b43656738ad1ad4d8b4d696b49ad2d45c81ce0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrlrrll part_llrlrrrlrrlrrllrrrrrrrrlrrlr

theorem part_llrlrrrlrrlrrllrrrrrrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ba4d68d9ac35ac6cb64d96c86cd88e9c753a1b61b3a63699a6b6980db16b4d686b35a366c6cd84d9b4da11b62ea35d2366c35ac6cb5365b21b670e620e717389ad1b68db42d9b139e173b08732e64d5a8dc6c5b3626d8db0b6c6d840dac6d836b1b34d9b05acda668f1b6826cd8b6a6e11b362da9b3684da669ada61b21b3399b0d9b361b36702da71b1b368d9c1b4d68d9ad04d6b1b36366c16ccda71a36b4735a08da9b339985acd99a35a6b46b4d6826cd8b6a6b366841ab3563659b2c3566ac738b39b45818
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd98b999cc6cd8d9b0d6c6c236d86c5ab668d9cc6cd8235b3a1ac6cd6969cb41d4e8dac7435b3626d2d0396d9b1b11b62d66c6ce3611bca8e5b61ad1b3668835b26d916e26b4d68b9d11b358d9b0d9acd682e6b4735a84d69ad1b361ccd69ad066b4d68d9ab5086cad53995ca8d6b61ad16b63689ad69b435b23365ad1cb6440d9acd46b5835a6cd8d916ce336635a6b46b4d9846b998d66c6ce35a0b999b38e61cd68da6b411b4b66b4d8d9688d9cc5b53666b30872d6b36366c235a6cd8d16cd8cd9c35a6c6ccd823765b246d4b5a6b635106acd58da6d166e4d748b43566cac6cad36d1b6856818
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrlrrrl part_llrlrrrlrrlrrllrrrrrrrrlrrrr

theorem part_llrlrrrlrrlrrllrrrrrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrlrrl part_llrlrrrlrrlrrllrrrrrrrrlrrr

theorem part_llrlrrrlrrlrrllrrrrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrlrl part_llrlrrrlrrlrrllrrrrrrrrlrr

theorem part_llrlrrrlrrlrrllrrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrll part_llrlrrrlrrlrrllrrrrrrrrlr

theorem part_llrlrrrlrrlrrllrrrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x76c370ec63b360e76c6c1ce1ce766c0738e70dc1d9b46cd86d9b00dd8e3c61ace71e638739c1ce39c3700f2c76c6c1db0dc3b18ee3701aea7638f180d59b16e26b4cb5b26c4da716cb2339c45b66c370cdad1b1365ad3689b45ad694d6ca1ad2d2d986c6ad5a8d6a231b362e713596c9ab19cd88b746e871b362738e7436366c460
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8e783c6c39cc6c36c731b61b0da6d1b3c987366c1b369b437381b35a399cc39cce60e7035a37985b26cb51ad636c1d8ce70e66e0d69b431b3b3870dc3679386e0d69ad1ad2db1b18d96c86cd8d65b20dad1b60e71b874e3707339c3a9d81ad35a35a6c860
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce39c3b3871cecd80d9b874f239c0d6a6ad61b367039c366c733986b6367306c4d6cd8d9c26cdb1c731b11b5a6b44f3872e4d621b5a4e6acc39a766c3606b4e365ce26c369c6b53607386cad35a6c9b3456a3669b3364cb650d69b34ad473356a0dc237986c6c6cf318d86b358da6c5a366c6b4b41b636c1ccd8e71b0e66c73b036d1b6431b6a4dad48ecd86766c36cd80d9b1b360d9b16ad4d689ad1b33670db0b671ad1b66c1365b886b54d68db1b16d9b0d8c6cb9c40dc6e0d9ad362d6946cd686cd68dc6c1d35a369ad060
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrrrll part_llrlrrrlrrlrrllrrrrrrrrrrlr

theorem part_llrlrrrlrrlrrllrrrrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6dc6e1c6e30d9d38dc6c766c0dd371cc0dc6e1ba03a372d39c71b8c18
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrrrl part_llrlrrrlrrlrrllrrrrrrrrrrr

theorem part_llrlrrrlrrlrrllrrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrrl part_llrlrrrlrrlrrllrrrrrrrrrr

theorem part_llrlrrrlrrlrrllrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrl part_llrlrrrlrrlrrllrrrrrrrrr

theorem part_llrlrrrlrrlrrllrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrl part_llrlrrrlrrlrrllrrrrrrrr

theorem part_llrlrrrlrrlrrllrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrl part_llrlrrrlrrlrrllrrrrrrr

theorem part_llrlrrrlrrlrrllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrl part_llrlrrrlrrlrrllrrrrrr

theorem part_llrlrrrlrrlrrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrl part_llrlrrrlrrlrrllrrrrr

theorem part_llrlrrrlrrlrrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrl part_llrlrrrlrrlrrllrrrr

theorem part_llrlrrrlrrlrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrl part_llrlrrrlrrlrrllrrr

theorem part_llrlrrrlrrlrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrl part_llrlrrrlrrlrrllrr

theorem part_llrlrrrlrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlll part_llrlrrrlrrlrrllr

theorem part_llrlrrrlrrlrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8db0ae5366c6d85728d9ad1b3615ca6cd68d9ad0ae50e656ca732b7851b363b0ad94d9b1cd856ce70a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd68d9b0d9b1b360db31adc686c6cd721d8d3b035c9b66c46d93ac1b4da36741b3662e671ccc6ce366137316cd3668d9b1b608dac5b34dc6c6c26cd8b5a6b1b39c36704366b3986cd66b1e3066ba9396cd9880d96c9b2d91ce2da6b518d973886cb64d96c8d9b45ab993573231b2e7440e98d9b46cd86cd8d9b0738e6c366c1bc8da366c3b1b360d69ab9946b4d5a86d368d69ad01ada4d97235749ad9b10d69ad1b368367386cd8366ce1738e398d9b1b1cd826cd9b0b99cc733986cd8d9b0d9b36046d4b95b62d913671cc5ce3399c371b1b361b36360872dac4da5b3363671b08da74b59ce3441aec653576328e656cd29b32b66c6cd850d9b46d5372a01b0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c2b65366c5728e66cc56a6b4da2b943c55b29cab651b3370ae5366c56ca0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x74e8f18e9d1ce0dc6c6cd86cd8d9b02d69b4b46b4f21ad35968da6d072ba53668e6730d56b4a6ae946cd39813a99ce1b36366c36c6b605cb4f23a6365a6b46d38366c6cd86cd8d9b023c66cd8d9b0d6c6cd81b9b470733671b361ccd9b035b36366c366b6016d38d366d1cc366c6cd86cd8d9b026da366c39ad6c70760b574cd1b36366c366c6cd810e6731b361b36366c3673816cd68d9b0d9b1b360d6a6d946cd366a1b4da8da6d026cd8db1b61bb02d69d1b4e86d3a369d06d4da399b0d9b1b4d811ccce98d9b1b361ad8d82d9b1cc6cd8d8734e6366c35a7346cd8139b99a1b721bac375a05b4cd369d1cc366c6cd86cd8d9b020
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrllllrlllrl part_llrlrrrlrrlrrlrrllllrlllrr

theorem part_llrlrrrlrrlrrlrrllllrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrllllrllll part_llrlrrrlrrlrrlrrllllrlllr

theorem part_llrlrrrlrrlrrlrrllllrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b362d9b1ad1ce39c366c1371b16ccd9cc6cd8239c7386e616cf31d0d758f03674e1ae9d0272e35a36c6cd86d8ec10d6ccd9b1c26cd8b5b6311b362d99b3b0d984d9b1763b0e7420daa6d51d2b59b13a56cda21ce36a6d502
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrllllrlll part_llrlrrrlrrlrrlrrllllrllr

theorem part_llrlrrrlrrlrrlrrllllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b662e669b36363704d9b16cd8d98e71b386cec08e55b6526d8b935c8e67663cc1b6b06eb0dd0435d49cb59b3846cd56d688372a6f151aad653956cd8d8a1ce36a6d502e5a7372370d916d8e366366c6b61b58d86cd8d9a09b63b236c70d9b4e86ce61b36367302d9b473361b36367306dc34d6ce1a8e6cd1b49d68d83669b346d8d36cd86c047652d732d913a6cd366c3669b360761cd99b360ec16ce336c6399b1b361ccd8d821adad2935a6cd8e45b638d98d69ad86e4d86d3682367652d732e6441b35b0d9c2b66c53b1b361bc15b370a3669b315aca6cd8d9c366c6ce0ad9cc50e55aca6ce2b71b6146aad4e6c6c57334a04
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrllllrll part_llrlrrrlrrlrrlrrllllrlr

theorem part_llrlrrrlrrlrrlrrllllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74cd8e99b0e71b361b3702d69ad1b2d3686b4d68d69b41b536a35b4e29b650d9b1b536a04d9b1b6c3616b4e8da7435a7474e8369b1b4d8738d9b023a66c73361b36366c39c6ce05b2e4d68d5a6d6c435a6b46b4db3620d6d38a6d946b9356b18da6d306d536a36ac6d5809ba374371ba0b5a7646d69386d3a3a7641b4d8e66c366c6d36043669b346cd8db06b4da369d0d96ce839c6cd86cdc06cd8d9b0e9d1d3874e8e986cd9b0d9b01b1b34d9a366ce1b360b69d1b3a1b3a36706d368da6d439c6d3604d9a6e8d85d3a3b270e9d1d30d9b1b361b366c08355ca9ab951b363b0adb1cd8536715b4d9b0a1b4da355d8ca6abb1940
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x74b66c6cd8db04d9b16cda62366c5b34d9b1b3609b362e71b10d6ce49ada46b66d8c4d9b16e483671b536a1b39c0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrllllrrrll part_llrlrrrlrrlrrlrrllllrrrlr

theorem part_llrlrrrlrrlrrlrrllllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce38d9c70d9b1b46e360b66c6cd86cd8d86b4d68d69ad0d69ad1ad06d8e0eb1d1d8e86cd8d9b0e6cd816d35a366d0d9b46cd8356a9ae651ad356cca1b4da35a6d40e90e669b363645b3638d98d9b46cdc86ccd98d9b1ac1ad366d031d3a3a6366c6cd86cd8d9b02d9b46b335b3606cd8d9b06cda366ccb90e66ce1b3636686b69c366c6cd80d69b51b368e6e404359ce361b334da6b4736073398db61b0d9b1b386d86cd8da6d0d9b3601e4c72db4b64748d9a6d8e3616cd8e366369b46d1b36360c0e656d8e29ccadb1c51b3636c2b66b46cd8536d86c56cd68d9b0a1ad4d5a8e55b329ccadb1e140
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae4b66c6cc6ce70d984da5acd6366c73608da5b363b1c6c26cd8b59b1b398d9b0435acd989ad69b6311ada935b36620d9b46d5372a1ce366c0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrllllrrrrl part_llrlrrrlrrlrrlrrllllrrrrr

theorem part_llrlrrrlrrlrrlrrllllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrllllrrrl part_llrlrrrlrrlrrlrrllllrrrr

theorem part_llrlrrrlrrlrrlrrllllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrllllrrl part_llrlrrrlrrlrrlrrllllrrr

theorem part_llrlrrrlrrlrrlrrllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrllllrl part_llrlrrrlrrlrrlrrllllrr

theorem part_llrlrrrlrrlrrlrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrlllll part_llrlrrrlrrlrrlrrllllr

theorem part_llrlrrrlrrlrrlrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c34b5a6ad1ab4d6cd886b4da369d06cd8db04d9b1b3465ad36cc8db362764369d1d3a8366c708d9b1b361a5ab4d6cd88d9ad26d9b10da6d1b3a8367386cd826cb64d5a8b5b3627591b6c6c4ec1d3a8ecc9d41b3636c10d99a574e8e70e71cc3989acae9c731ccd8691b32b9c73873361e3136574ce6366c3920
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrllll part_llrlrrrlrrlrrlrrlllr

theorem part_llrlrrrlrrlrrlrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36363663d3ad8e8376c701d3d983b31e67386ce01f930eea0366c6b3669b3606cd8db07a4ece636c0d76535b1d03d275cc6b41e4ed380f69c3c86eb638376c40366c5b36361ce2d91b362d9e4c4d9b16c86ad64e56ce23366ccb5a6c46c39b45b36a23596b49ad362d969b44679335c9ac7272d93588c6cd5cc8cd9aad5180f270e59ce3b31da6c0d8f598706ace66c636cb436c639e46c6cd8793b4d83790db01b363364d96c8d9b16c9b2d90d9b32d6691b1b370e1b363366c706ce59a96b348b66c4d9b16cd881b0de8ce46cce4f931b878e072e4d6365b26b0e717389b2e46cd8b66c70dc5b3620793c86b7471b23966a72d98d686cb394d96c9b2d90360
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce38e6398d9b1b61b36361b3b0d9839c731b361a6cd68d9b4366d1b360d9b1b360363969a5b38e4f1c6c2733a366392d9b1b3661b3636c1b39c36610d9b2e4d9c7306b4d99b3066b93595ce3936620
  decide +kernel

theorem part_llrlrrrlrrlrrlrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrllrl part_llrlrrrlrrlrrlrrllrr

theorem part_llrlrrrlrrlrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrlll part_llrlrrrlrrlrrlrrllr

theorem part_llrlrrrlrrlrrlrrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x74e395d8e29ada9c43674e0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cda35a6b4367383366b1ad35a1b366c18da6c6b4d686cd9b066b3635a6b4366b4d6830d6a6b51ab699356d93886d35a35a6b50731ab54d56a8d6c9c5cb64da26b4e8b65b26d910d69ad1ab5356a83b1c1ab5356a356d9389ad990d69ad1ad4d6a0e6355aa6ab5472d93722d96c9ad9135a6d16cb64d6c886b4d6a355ca9aae65076380d9b1ad85b3635b09b36396c2d9b1b2d846ce74366c2e6c6d35a1b3706371d3a1b3619b368d69ad0d9cd8340
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3670cda6b50d96c8eb1726b535a8d6a366c1b3a7436c0d6ca6cb46cb4d6cd886b535a35a6b41ad4d9c7386e7036cd366836731ccd983669d8ce6361b3669b34730366cd86d9a6d06d35a1b669b4369ad03674e1b60366d1b361b36366c1b4d6cc36366b90db1d81b66c4eb50eb470d69b6473836696cce6636626cd8b59ac6d8c46cd2d66ce1399b16cd9b1c21ad9a4d6b5348d749b34b66900
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a399b1369ce2e64d7320d69cb9c3586d9a6cd80dc9ad366c46b4cdad8d60399a6cd8d85b363636c70d9b1b51cd8d83a46cd8e761b0b6747386ce8e706cd8d9b0d9b36046cce4b969b4d8d91d2366c6cd85ce3a39c70d9b1b361b36366c086d4b5ad1a359b31738e39c70d9b1b308da6cd2d9a6d8d8d840db34d968761da386d96a6b50ed0eb4706d3670e9c2e99b1d3361b36366c3673604ec5d46d8ba46cd8d6c366c6b608da7474e1b38ba70733cc760db61b8399ce86cec70273398d9b16b4da1b362d9b10366d385ccd8e66c366c6cd826e8d8b59ac6cd8db046ce38dc2d9a6cc6ce70d9c1399cb1ad8d9b0db1b6080
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlrllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3368b669366d8d88da738e637309b59ab40d9b16cc9b2d9b11ad4d9b136cd36883669b3476385b4e8e98d69d1d3835b1b609b4e62e66c74cd8763846b358d9b1b60ba6731b4e8e986cd8d9b04db61b16cd399b0d9b1b6086ccd9a398da7474c6cb69c1b63835a69d3363a6730e703635a9cc5d38e6369d1cc366c6d826cd8b669ccd1b63840
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlrllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b34b669b346d8c4d9b16b53988d9b16b4e66273362d9b10d5b34d26b5a691ad69366c5b3483999ce31cb66c361b36369d1d386cda36701cb64d6c8d6c9b435a6b46b64d6c81cc7338e718d9b86cc366c6cd86cd8d86cd9b0d9b0399cc6d8d86d3a3674366d1b3a0d9b361b3603d27906b366c35a6ce39c36ce0369c6d386b4d8d6c9b40d8d9b33636c71b6381b3635a6c35a6c6b4d681cc0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrlrllrrrrl part_llrlrrrlrrlrrlrrlrllrrrrr

theorem part_llrlrrrlrrlrrlrrlrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrlrllrrrl part_llrlrrrlrrlrrlrrlrllrrrr

theorem part_llrlrrrlrrlrrlrrlrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrlrllrrl part_llrlrrrlrrlrrlrrlrllrrr

theorem part_llrlrrrlrrlrrlrrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrlrllrl part_llrlrrrlrrlrrlrrlrllrr

theorem part_llrlrrrlrrlrrlrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrlrlll part_llrlrrrlrrlrrlrrlrllr

theorem part_llrlrrrlrrlrrlrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4e8e9c369d1cc3635b4c6b51ad35a1ad935a8d69ad06cd8d9b03a66c74cd866b535a359ad0d6a6b46b4d6835b1c0e66c6cd869b4d8d9ac369b1b360d9b1b06cd8d9b0cd9b1b36b06cd8d9c1b630366c6cd86cd8b5a6b4365c86cd36635a6d1b4e86ce2e9d01b366359b3606cd8d98cd9b1b386ce8e706cc3666c5b3a39c39c730d80d9e5386b60
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrlrll part_llrlrrrlrrlrrlrrlrlr

theorem part_llrlrrrlrrlrrlrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d8d9b0e70f6366e839d80d9ae91b366c61b36366c1b59b1acd839e43c9db1c1b4ea9b6380ec6c6f27900e5a73e43c9e6c7037660ee1b81b366ec360eb0d6c63c9d6c741b6d381bace0db1b1db1c06ed23790dd1bc803b276c707366c363b370db01bb2d0e5a76370e6c0366d873619b36c39b0c6b4d68d6a6ad50dc6cd6834d69ad1ab5355aa1b6366b4186d35a35a39c6b4398d69ad1b3a61ce35a1cc35a6ab9946b4d56ab06cd68d69ad06d8c6b4d995b328d9e4c6ab35789a0d9ab51ad35a0db1c072bc535b1b85adc3708d996cc9b6366c366e0cd9b1b361b39c1a0369b472adb1c535b638a1b3a740
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce366366c6cd86e6c0e71b1b361b4d96a366b5a4366b46cd80d6c6d8e366356d9b06d9a1b363b00d999b3398dcd86c1ae5a6ce3980f19736389b36362d9b1cd846ccb669366c6c5b39c36621b3573235a9ab6640d9d3ca1b360
  decide +kernel

theorem part_llrlrrrlrrlrrlrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrlrrl part_llrlrrrlrrlrrlrrlrrr

theorem part_llrlrrrlrrlrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrlrl part_llrlrrrlrrlrrlrrlrr

theorem part_llrlrrrlrrlrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrll part_llrlrrrlrrlrrlrrlr
