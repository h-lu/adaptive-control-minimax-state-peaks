module

public import PeakReview.Proofs.MixM4.Part0107

/-! Mixed root 4, leaves 2121003 through 2140440 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrrrllrlll : start.l.r.r.r.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b34d9b1b360da6b61ad0d9a6b1b36366c1935a9b1b361cad4d5a8d5a9b06b2d9b0d9a56b4d20d69b16ad4d86e2dc4d68ba5d26b446b4d8d69a3666c5ce36226cd8d9a356a6c6cd8366c6cd86b32d66c0366c6cc6cd9c366c7306b64d686cd8d9b0d9b1b367036711b334d9c6c73360d6c6cd86b43669b31b38d8e66c1ad3681ccd8d98db1b61b361b636c39b0396c9ad90d9c6c73361b4dc636c69b36073863a57629ab51ab535a1b36366c39d0adb16b626b4473362d69b0db1b61cc5b636c36220c
  decide +kernel

theorem part_lrrrllrrrllrllrl : start.l.r.r.r.l.l.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrllrrrllrllrrl : start.l.r.r.r.l.l.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1cd8d8d98d9ce1b3706d8db06d8d9b0e6d035b1b361b4d6c0db1b61ce1b36361b4d9b1b360d9b1b361b636c06cdb0da0e5b629ae51cad94d5a86b62d9cc4db16d88db16ce629b62db141b4b6c535ca3695b629ab50d9cc6cd86cdb066b62d9b1365b6220db15b3629b4adb146d8adb14e574a1b3670b99b135b16cd88b67316cdb09b62d9b111ad8b66c4d96d88b6c5b36272e91366c6cd86b6366c15b36c366c36c6cd82872b94d5a8d5a9b0db15ad8a762bb146d8adb14d5a8395d29ab51ab5361ad8ad9cc53b15d8a36c56d8a6ae500
  decide +kernel

theorem part_lrrrllrrrllrllrrr : start.l.r.r.r.l.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ad4d5a8d5a9ad43695b629cae51cadb14d5ca0e5729ab51ab94d5a86d8b6c4d6c8b696d89ae443674e86cd86ad4d5a8d5a9b06b4d8d9b0d5a9ab51ab5360356a6c6cd872b65356a35729ad41ab53635a9b0da56d8a6ae51cae94d5a81b34d98d674c6cd8366c6cc6b4d8d9b00
  decide +kernel

theorem part_lrrrllrrrllrllrr : start.l.r.r.r.l.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrllrrrllrllrrl part_lrrrllrrrllrllrrr

theorem part_lrrrllrrrllrllr : start.l.r.r.r.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrllrrrllrllrl part_lrrrllrrrllrllrr

theorem part_lrrrllrrrllrll : start.l.r.r.r.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrllrrrllrlll part_lrrrllrrrllrllr

theorem part_lrrrllrrrllrlrl : start.l.r.r.r.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8e71b0da6d1ad3660d9c3369ab61d36d064d99a738d8d9b072d935c86cd8d9c366c6cd83930d9b1b1b386b4d9a36c69b3606e361b1b3639c6c356d1ad3660d9c31b36366366e1ce1b36360d9b0e366c6cc6b39c3666c1ce18356c6d361d4d5ad066ce98ec26cd8d9b1b0da6c6cd83935b1b4d86d8d6c186b66c61ad368d69b36c0d5a9b46b94e683670cd5ad1ab5a1d4d56d0726366d87386cd8d86d36c68d9b1a6d8db01b8d86c6b4e70d9b1b0da6d1ad3683670c0e4
  decide +kernel

theorem part_lrrrllrrrllrlrrl : start.l.r.r.r.l.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38
  decide +kernel

theorem part_lrrrllrrrllrlrrrl : start.l.r.r.r.l.l.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4db1b60db1b61b360e72738734d9b1b36039b46e1369b1b4db1b606b5368e6a7307318d9b1b1ce31b36366c36c6d836c6cd86cdb01b2d6b1396c86d8db0d9c366c6c366c6d36c6d80d6c9ad036c6cd86cdb06cdb0e6c1b2e5366c6cd8366c6c9b36366c06d8d86c6cd8d369b60db1b61b360d729cd1b2d366c6cd80db1b0d873638e6366c6cd86d8db06d8db0e6c0d96ad355a86cb6436c6d86cd86cd8e70735366c6cd8366c6cd86b6366c06d8d860
  decide +kernel

theorem part_lrrrllrrrllrlrrrr : start.l.r.r.r.l.l.r.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d98db1ad86cd86cd8e70365b49ad90d9b1b1ce361b4da36c69b3606ce18e666cd8d8dc706cd8d9ac35b1b3606cd8e62d9b1b136c6cd86cd85b636c366c230db16cd89b2dc46d8b66c4d6c86cd8d9b0db1b360b66c6cd86cdb046c6d8d366c2db1b61b3618d69b636c19b3634db1b60c31cada535728e5729ad436c5b36272d916d8adb14e56d28365b626b645b2db135a26cd8d9b0d9b60ad6c5b3626cb6c440
  decide +kernel

theorem part_lrrrllrrrllrlrrr : start.l.r.r.r.l.l.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllrrrllrlrrrl part_lrrrllrrrllrlrrrr

theorem part_lrrrllrrrllrlrr : start.l.r.r.r.l.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllrrrllrlrrl part_lrrrllrrrllrlrrr

theorem part_lrrrllrrrllrlr : start.l.r.r.r.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrllrrrllrlrl part_lrrrllrrrllrlrr

theorem part_lrrrllrrrllrl : start.l.r.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrllrrrllrll part_lrrrllrrrllrlr

theorem part_lrrrllrrrllrrll : start.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b34d9b1b3435a6d0d69ac6b6366c1a35acd61b4d6c39b41b34d69ac371c0d669b36366c1ad3686b4d6366c6cd8369c1ad66b0da6b61cda0d9a6b4d686e360366c6cd86cd8d9b069b635b0e9b60a6b4d6366c6cd835a6d0d9a6b46cd8d9b06ce07336366c366c6cd9c0d69b4366c6cd86b6366c1a359b1ccd8d9b06d35b0d686b4d6366c6cd8369b00c
  decide +kernel

theorem part_lrrrllrrrllrrlr : start.l.r.r.r.l.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3363671b1ccd8369ad87368366c6cd1b363671b06e360d69b1ad361cb935a35c9ad06b4d8d69b0e66c672d35a035ca6b51ab94d6a1b636c39c33696d8a6b941ad35a2e56a6b50d9b1cc66cd8e70a1b4d8d69b630d69ad1ad4d6a0d6a6c6b5361ae4d68d6a6b500d9c6c6cd86cdb1b60d6c6cd86cd81ad935a1b3639c6c366c6cd835a6d06cce4db1b61ce1b4db0d835b1b361b4d6c0d9b1b386d8db0d9c36c6c7306d36c39c06ce36366366c6cd86d8db06cd8d9b0d9b6035b1b361ad0d9b1cc738d86cd8d9b636c06b4da0d99a6d8db0d8e71b06b6366c369ad81b3636636c6d87361b636c39c0da6b61cd8034
  decide +kernel

theorem part_lrrrllrrrllrrl : start.l.r.r.r.l.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrllrrrllrrll part_lrrrllrrrllrrlr

theorem part_lrrrllrrrllrrr : start.l.r.r.r.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b46c369b1b360d69b435b1b361b635b064d9c6cc6cdb0e63671b06b64d686cd8d9b0d9b1b39c0d69b40e71b1b31b366c369b61ce072d935c86ce70d9b1b0da6c6d360e4c6ccd3671b1b360d6c6cd61ad90d9b1b31b39c366c6c1ae4d680d66b46b4d86b58d66b41974dac37429b36366cdb035a6d1b4e60d69b4366c6cd86b58d66d0686d3636730d69ad1cb539a0e4cd5b46b5361b58d5ad064db1b61b361b3639873398e66d8db01cb64d721b36366cd835a6c6d360d9c40ce746e15a9ad8d9b0d6c6cd834e9d1ba146b6366c3a6ad832dd1c5366c6cc6cd8d9b06ce26b6366c3a6b60c872ae9ad873a1728e8e746e169b36366c35b1acd82e9d1ba11b6418
  decide +kernel

theorem part_lrrrllrrrllrr : start.l.r.r.r.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrllrrrllrrl part_lrrrllrrrllrrr

theorem part_lrrrllrrrllr : start.l.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_lrrrllrrrllrl part_lrrrllrrrllrr

theorem part_lrrrllrrrll : start.l.r.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l (by decide +kernel) part_lrrrllrrrlll part_lrrrllrrrllr

theorem part_lrrrllrrrlr : start.l.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6ba5a6c36c37439758c3d9cf20f2366ce37186ce6c0d9cb635a1ae61d36c0ee385e5ce1d38d87a4e5d9c3a03bc8e07d272f1c1be483c8ed8d9c370dd8639c7638798e3b1ad8076e1cb9c1e4dce001fc272f611e4ddc7081dd266e333a71cec1b6366c360d9b1ccc72e63a5b039d60dd3b0cd1ace71ce874db0c1b03d8b4e963d3a3741c6b666cc3674e81d669d8e5d303b3836b1ad66b001db31b61b86e8c79c74dc1d8dc386ae70e69e3a03e4de23790359b98d9b0dd0e761874ccd3c978e1e38e7600f46678e8e9b60e9b61c1cb4d8dd70e1d2de01d4dd36c33403ec2e939723c9799cf20f21d9bc83c8d9cb63c66e06ce600eecc631cb5b8e37186ce9b41ce874db34300
  decide +kernel

theorem part_lrrrllrrrl : start.l.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l (by decide +kernel) part_lrrrllrrrll part_lrrrllrrrlr

theorem part_lrrrllrrrrllllll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrllrrrrlllllrlll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd9c366cd836c6e60db1b9873a0d9b1b1b36366c1b363668d6cd81b36366c6cd8366c6cd8d9b01b38d9b1b34366c6cd8d9b0399acd8738d9a6c0366ab46acd995ca86cd8d9ab0399acd86ce366c6b06ce70d9b381b3670d9b360db1b981b36366c3968d6cd86cb90d9a6c6cd8d9b06cd8d9a366c6cd80d9a6c6cd8d9b06cd8d9a35b3606cd8d9b1b34366c6cd8d9b006cd8d9ab0d720
  decide +kernel

theorem part_lrrrllrrrrlllllrllr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b366c3671b36360d731b367035cc6cd9c1b4db03a6cc6e63986b36366c6cd8366c6cc6b66c06cd8d9b1b360d9b1ac6b4399b34d86cd8d9b1b340365b589cb64359b1ad9b06cd8d635a1ccd66c3671b36366073359b0d9b1b363660d9cc6cd9b01b98d9b0d9ce1b383a6cd86e6366c0e9b386b98d986ccd8d9b1b360d9b1b31ad01cb64d720
  decide +kernel

theorem part_lrrrllrrrrlllllrll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrllrrrrlllllrlll part_lrrrllrrrrlllllrllr

theorem part_lrrrllrrrrlllllrlrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ccd9b0d9c6cd360d731b367035cc6cd9c1d36c0d9b1b361cb66c1b36366c365c86cd36366c6cd8366c6b1b36366c06cd36366c6cd8366c6cd1b36366c0d9c6cd8d9a1b36366c6cd80366ab46acd995ca86cd8d9ab0366c6cd8d9a1b33635b3606cd9b0e66b36073359b0d9c6cd35835cc6cd9c0766366c35b361b360d9b1b361ad9b06cd8d9b0d968366c6cd872d1ad9b0d9721acd8d9b1b360d9b1ac6cd8d9b006cd8d9ab0d720
  decide +kernel

theorem part_lrrrllrrrrlllllrlrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b36366c6cd8366c6b1ad0e66b361b38d9b1ac0e66b361b38d9b1b306b98d9b380dcc6e361ad9c366c1d366c3cc6cd81d366c3731b383666c6cd8d9b06cd8d9a35a0365b589cb643a6ce1b6346b36366c6cd835a6c6b41acd8d6cd835a6c6b4399acd86cd8d9b1ac06cd9c366c367361cc3cc738dc1ae70d9b036c6e361ae6367074dc6c3cc6cd8072d935a0
  decide +kernel

theorem part_lrrrllrrrrlllllrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrllrrrrlllllrlrl part_lrrrllrrrrlllllrlrr

theorem part_lrrrllrrrrlllllrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllrrrrlllllrll part_lrrrllrrrrlllllrlr

theorem part_lrrrllrrrrlllllrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd9b0ae66cd8535cc5b3670a367315b3670a6b98ad9ce143671b36361b3636cd81b366c399acd81c73366c2d9b1b584d9b385ce366c22399b361b3636b06ce6366ce056cd9c2d99acd84d9b16ce7089acd8d8d6cc6b50e66b361b36366c6cc0e366c6d61b33635686cd9b0d99acd814367315b3670a6d8b673146b98ad9cc536c56e62873359b0b671b34d61399b361738d66c2399b3615ce359b0a6cd9b0b99b36141b3670ad9b3614db16ce70a367315b3670a6d8adcc50d9c6cd3616cd8d9b1b34273366c2e71acd84738d66c2b671b34d614d9b361738d66c280
  decide +kernel

theorem part_lrrrllrrrrlllllrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d8d9b30d9b60d9b61b8366c6cd8d9a1b34d8d686cd9b0d99b33606cd9b0d9c6cd8d835cc6cd9c0366c6cd61b635b0366cd8738d9b06b6367306b98d9b38369b6074d36c6366c6cd8d9a1acd8d68359b1ad9b06d635a1ccd9b0d9c6cd35806d8d9b0d68366ce173366c26ce70b66ce11b39c2d9b36135cc5b39c21b36366c6cd0d66c6cd8d9b0366cd873359b038d9c6cd3585b36366c6cd09ccd66c2d9c6cd35841b366c2e66b361367385b36708d9b385b366c26b98b66ce10d9b1ad9b06cd3635a1ccd9b0e71b336071b38d9b1ac366c6b66c0d9b361ccd9b0380
  decide +kernel

theorem part_lrrrllrrrrlllllrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllrrrrlllllrrl part_lrrrllrrrrlllllrrr

theorem part_lrrrllrrrrlllllr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrllrrrrlllllrl part_lrrrllrrrrlllllrr

theorem part_lrrrllrrrrlllll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrllrrrrllllll part_lrrrllrrrrlllllr

theorem part_lrrrllrrrrllllrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b2
  decide +kernel

theorem part_lrrrllrrrrllllrrlll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b1b360b5a6c6cd8d9b04d69b1b36366c16b4d8d9b1b3608d9b1b36366c16cd8d9b1b3609b36366c6cd83369b1b36366c10d9b1b361b36366c1b36366c396cd81b36366c366c6cd8366c6cd86cd8d9b01b61b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b066cd8d9b0d9b1b3608359b1b36366c16cd8d8d9b1b3609b36366c6cd82d69b1b36366c11b36366c6cd82d9b1b36366c1366c6cd8d9b05b36366c6cd821b36366c396cd8366c6cd872e4366c6cd86cd8d9b06cd8d9b0d9b1b36036c366c6cd86cd8d9b06cd8d9b0e5b3606cd8d68d9b1b360d9b1b361b36366c06d80
  decide +kernel

theorem part_lrrrllrrrrllllrrllr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b98d9b3836c6b98369b61cda0d9b1b1ad9b06cd8d9b0d686cd8d9b1b360d69b1b36366c06ce366c6c366c6cd8d9b0399b361ce366c6c0366c6cd5a1b635b0399b3361b38d9b1b306cd9c366cd81ae6366ce0db1ae60763635cc68d9b1ac6b66c1b36366c35a0d9a6c6b66c1b363668d686ce366c6cd8359b1b36366c01ad8d9b0d6d80
  decide +kernel

theorem part_lrrrllrrrrllllrrll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l.l (by decide +kernel) part_lrrrllrrrrllllrrlll part_lrrrllrrrrllllrrllr

theorem part_lrrrllrrrrllllrrlrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b366c399acd837386cd9c0d731b367074ec0d9b1b361b36366c1b36366c366c6cd81b3635a366c6cd8366c6cd1b36366c06b4d8d9b1b360d9b1ac6cd8d9b0366c6cd8d9b06cd8d9b1b3600d9cab51ab371c572a1b36366ad03671b363586cd8d9b1b3606cd9b0e66b3606cd9c399acd835cc6cd9c06cd8d9b0d972396cd86cb64366c6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0e5b3606b4d8d9b1b360d9b1ac6cd8d9b006cd8d9ab436c6cd80
  decide +kernel

theorem part_lrrrllrrrrllllrrlrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd99b0d9c6cd8d98366ce1b366c0d731b36706d8dcc0ec6ce1ad98e61b36358d9b1b360d9b1b361cb66c06cd8d8d6cd8366c6cd1ad0d9c6cd8d9b06b36366c6cd80366b1b355a86d8d9b0359b1b36366c1b36358d68733669b0d9c6cd8d9a0733666c3671b363660d9b386cd9b01b66366c366cd86cd83b1b361b66366c0ec6cc6b663986cd8d8d9b1b360d9b1b361cb406b6366c35a0
  decide +kernel

theorem part_lrrrllrrrrllllrrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrllrrrrllllrrlrl part_lrrrllrrrrllllrrlrr

theorem part_lrrrllrrrrllllrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.l (by decide +kernel) part_lrrrllrrrrllllrrll part_lrrrllrrrrllllrrlr

theorem part_lrrrllrrrrllllrrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8ad7314db16b98a36c56d8a6d8adb14366ce173359b09b3670b99b3611b3670ad9b385367385b3670a0d9cc56cd9c29b62d9ce146d8ad7314db15ae62873359b0b671b363584e66cd85ce3669b08e66cd8573359b0a6cd9c2e66cd85037315ae629ab4e5728d5a9cae506b35a2d69ad1359cae46b395a81ccd9b0b9c6b361399b361738d69b08d9b3615ccd9b0a73366c2e71b36141ae62b67314db16b98a36c56d8a6ace56a359ad10e66cd85ce35a6c273366c2e71acd8473366c2b99b3614d9b36173366c280
  decide +kernel

theorem part_lrrrllrrrrllllrrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3670b99b361367385b36708d7316cd9c26d8b67310d9c6cd8d61b3636cd81ccd9b0e71b34d81c73359b0b671b363584e66cd85b38d9a6c20e66cd85b38d9a6c26cd9c2e66cd846cd9c2e66cd84d7316cd9c21b3636cd8366c6b1ac399acd86ce366c6cc0e3671b36361b3636cd81b366c399acd81c0d9ce16cd9c26ce70b673846b98b67384d7316ce7086ce366c6b42d9b1b36366c139c6cd8d685b38d9b1ad08e71ad3616ce366c6c2738d69b0b9c6cd36106cd9c2d9b361367385b36708d7316cd9c26b98b673843671b3635a16cd8d9b1b3609ce3669b0b671b3635a11ce35a6c2d9c6cd8d684e71acd85ce3669b080
  decide +kernel

theorem part_lrrrllrrrrllllrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllrrrrllllrrrl part_lrrrllrrrrllllrrrr

theorem part_lrrrllrrrrllllrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllrrrrllllrrl part_lrrrllrrrrllllrrr

theorem part_lrrrllrrrrllllr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrllrrrrllllrl part_lrrrllrrrrllllrr

theorem part_lrrrllrrrrllll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrllrrrrlllll part_lrrrllrrrrllllr

theorem part_lrrrllrrrrlllrll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrrrlllrlrll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74d36c636cc74d8369d31d8e68366c5ca9b3634d9b186b6336714e9b31b6390366336715b329b63935b1876335b14e6cc76341ab4d9b16ce23956a9b363366c60726366c6b1b635a1ccd66c3671b363581b366c3671b60d6c6cd9c076366c35cc6cc3a6cd876366c0e9b31b6398798e9b01b2d935c874e636c68ece1d3983b1d346ccd66c366c6d80d9b19b3629d8d9b0d731b381d8d9c35b18e9b361d8d9c039b1b10
  decide +kernel

theorem part_lrrrllrrrrlllrlrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8b95366c69b3630d9b19b38a7636635b1a0d969b362d9c46ccb5366c66cd8834cd5a6cd8b6711cab54d9b19b3621b39968d66ce2e64198ec6ce1ad8e61cd9b0ec6ce074d98ec68ecc74e6073370cd9b18d9b386cd87339b0d98367386cc6cdc31d8dc6c35cc6cd806e3626cd8cd9b18ec6ce1ad8e60ec6cc6b631cd9b0ec730366572a738dc3366c61b36336714d9ce1b386cdc3036710
  decide +kernel

theorem part_lrrrllrrrrlllrlrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrllrrrrlllrlrll part_lrrrllrrrrlllrlrlr

theorem part_lrrrllrrrrlllrlrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3636738369ad8366d86e0e731ccd9b0d9c6c1b370e66c35b1b36700d96d89cb64399b1b26ce6366e06ce6366c36c6cd81cd36c63cc7343a729d381b36c3708da6d86e1b8c73366c366c6d835cc6cd9c0d6c6cd9c1b4db01b2d66ab50e5b21b39c366cd836c6b9836c6ce61cda0e69d31b335a6c366c6d681b336c366c6b4366cc73366c0365b26b640
  decide +kernel

theorem part_lrrrllrrrrlllrlrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7398e66d8738d8366e1b38d86ce6366ce03b1a6b631cd98ec68734e98f31cd039b1b84e69d8c74e61d398e9c1b362e54db1a6cd8c36c66ce29ce4ec681b38636731b36706d8d6c1b4d6c39c1b4ec63666b4d86cd8d6b40d99b361b36361b366366cd806cb5ac4e5b21ccdb0dc6c367386ce70367386cd9c1b6366c0e9cc6d8c7663a686d3a63671acd86cd8d80d96c9ae40
  decide +kernel

theorem part_lrrrllrrrrlllrlrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllrrrrlllrlrrl part_lrrrllrrrrlllrlrrr

theorem part_lrrrllrrrrlllrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrllrrrrlllrlrl part_lrrrllrrrrlllrlrr

theorem part_lrrrllrrrrlllrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrllrrrrlllrll part_lrrrllrrrrlllrlr

theorem part_lrrrllrrrrlllrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrrrlllrrrll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccd8dc6c35cc6cd9b036c6cd986cdb039a6d8d1d3a687398e7039726b439a74c73987336371b0d9b31ccdb01ad8cd9b18ec6ce1ad8d90e69b631b63a6c0738d88dcc6cd9c1b4db07368e706cd8d8d9ac3666cd8d86cd8db360366cd86ce36c1ad98d9b3601b2db139721ccd99b0d9b1b0d9b31b366c0d731b36706d36c0e9cc6b98e61ce63b1b0733a63666cd8d86cd8db3600d96c9ae40
  decide +kernel
