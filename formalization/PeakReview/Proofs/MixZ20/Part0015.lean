module

public import PeakReview.Proofs.MixZ20.Part0014

/-! Mixed root zero, proposed leaf ranks 18663509 through 18685879. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrllllrlrrllrrrlrl : start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7334d68d99b1b2d835a6b47334d96835b1ad0d669b347336399a1ad35a36669b3341b3636c0d5a9ad3586d359ac1b361d368e6d439c0e5ad361d2d66c1cb5a6b0e96b4d681ad8d6c1acd58d66ac39359ad1b35686ce03666cc6b8b61b38e3663a66c1cce639c5b0db1c6cc6cd8ce606b33598d66b306cd8d9b0d69ac3666b1b3361d8d8e63a66c0d69b361acd9a06cd3668d99b1acd835a6b47334d9a0d9ad1b35835b1ad1ab5365b306d8db01cb99c396c8e97334d874b9b1b0399cc6cd983599b4e1accd69c1ad35a1b34d6359a9acd836c6d00
  decide +kernel

theorem part_llrllllrlrrllrrrlrr : start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b336368d9ac6e0d99b1ad1b3358e5b0366cc6b660d9b1ac6cd366359ac1b35a366b0359a9b34d61ab53669ac1b636c1ccda6d0d9c0e69a72d9b0e5b306ce6367306ad4d66ac35a6d0d99acd61b36039c6e1b4c6ce36636c39c74d86e06b33598d666b306b4d6359b0d66b1ac6b34d981b3398d66c359a6cd1ccd8e6c0d66b46cd6835a6b1ad3356a06ae69c8e6731cce60d966ccd986b4d686cd8d99ad00
  decide +kernel

theorem part_llrllllrlrrllrrrlr : start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrllllrlrrllrrrlrl part_llrllllrlrrllrrrlrr

theorem part_llrllllrlrrllrrrl : start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llrllllrlrrllrrrll part_llrllllrlrrllrrrlr

theorem part_llrllllrlrrllrrrr : start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74e334e999ccc6b9872d360d99a6ad3568d69ac0f2c6b66720dd1673331c39c6726b97435ae0d6b8e872d7035b1d874ec07338d8dc70dc71b383b1ad86d8d878e9b0373871d31b638d9c1cb5b0db0db870dd871b8e0399b1a734e8e6c6d0db1c763a01acd4e9c6b70da1d33a740d99b1acd874e36399b07334e66c3671b1b33981ccd726b4079c668db16e2763398b9b11cadb1b1ce1d38c0d5d8e370e9c46cd3639c70d9b1ad1b336368359cce6366806b638db18dc8e9d18d6b1b61b370d9b074e8d9b1b3606d63b0ec741d366c3a3a6cc74371e380e5a6b474e3874e3671a3a746cc399cc3a69c7327333990356e2dc4d91b2cf1b1c6cc6b4e00
  decide +kernel

theorem part_llrllllrlrrllrrr : start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_llrllllrlrrllrrrl part_llrllllrlrrllrrrr

theorem part_llrllllrlrrllrr : start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_llrllllrlrrllrrl part_llrllllrlrrllrrr

theorem part_llrllllrlrrllr : start.l.l.r.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llrllllrlrrllrl part_llrllllrlrrllrr

theorem part_llrllllrlrrll : start.l.l.r.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llrllllrlrrlll part_llrllllrlrrllr

theorem part_llrllllrlrrlr : start.l.l.r.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x73364d99a6cc35b34359b1accd618d6d1ab68e83572d346cb65b06e83666734d398da706cd8e69b0d9c6d3606b4d3599ac6b360d9ac6cd681b3635a6b438753b0d6b346b4d9a0d9a6b4d686d981cd8ce670da71b31b36360d96cd8d60d671ad1acd8d68d9a6c1d0ea751ad35a723a035ac56b62c6d8ba46ce70e70ad6cd1b361a4d9cb6166cd5a2d035d63b1337486ccba66699ad3036972b71723ac8d66b4d61d0e9a3a7511adb15d2c74a1baa0
  decide +kernel

theorem part_llrllllrlrrl : start.l.l.r.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llrllllrlrrll part_llrllllrlrrlr

theorem part_llrllllrlrrrlllll : start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1bd2d0f43ce16b5a6b45a1e4b758bc40
  decide +kernel

theorem part_llrllllrlrrrllllrl : start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x736370da6c6d360d999b3363660dae71c0e7474e86ad6356b06ce70366c733661acd686b35a35ac1b3638d835b8c75919ce3a743666b1b34d66835b06b998e8e9369ad1b361b60369b1ad361b34da35a6d81b336366c6c3666c6ccd81d38e9d0d66c74d86ccd8d66c074e8e9d0d66cd1acd9a0e71ce06ccd98d9a6cd835a9ad4356b1acd9a1ab535a8369b51b87306d3635b0d69b61b4d6c0d9b1ac6cd8d98d66c0d7386cb5a6c6b40e9d4753a86cd36668d9a6ccd81ce3a740d9c6c6cd8d9c1acd5a1b38d99cc356b341ab5356b0da6b50d9b1b3600
  decide +kernel

theorem part_llrllllrlrrrllllrr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x72b4e5728e9d1d35a1b34d9a3669b341b361b36235cac74bb1c3666cd8e703a399ce10f15e29e2bc51d35a8d69ad60d66c6b361acd3669b039c73c0d9b8472b94f15ca35ac6d6872d9a396b341b36369b0d9a6c6cd3606cf1e073a39d820
  decide +kernel

theorem part_llrllllrlrrrllllr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llrllllrlrrrllllrl part_llrllllrlrrrllllrr

theorem part_llrllllrlrrrllll : start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrllllrlrrrlllll part_llrllllrlrrrllllr

theorem part_llrllllrlrrrlllr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7a7a60ceb4b9731ae60d96b3607e40e6c39b358dd8786d36b0e7607607c4e8dc9b61d3b06ce4da6cc3726d981b3639c35ac6d1d8e06b568dc71b3639c01e7a433e2e67384d6cd21de403ad274753a1d38d68d96ccd9c0d9b4d8d9836672e706d6c6c0e5a6b6687586ccd96cd836cd03b3274754ea035d2e9ad988e0
  decide +kernel

theorem part_llrllllrlrrrlll : start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llrllllrlrrrllll part_llrllllrlrrrlllr

theorem part_llrllllrlrrrllr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7c4b761ab74ec31c8e7871a6dcc34d6c6b61d36c0f16e8c0f506dc60dcac72e9d0d699d2e4e96c35b03c8e9749ad2da41b73631d38ea75061f0ae53d15ee0a3a9d4753a87334e66c35c9b360e669b38733939c6c074e3a9d41b4b5a4da5ad20e5cae474cea74396b1b1b3a4d9ce0f466cc0f48d725ae49ab92e973100
  decide +kernel

theorem part_llrllllrlrrrll : start.l.l.r.l.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llrllllrlrrrlll part_llrllllrlrrrllr

theorem part_llrllllrlrrrlrll : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b5356a366c6d4da87468e5729cae51ba374356b1ab668366c366c435729ab51b38ea70d9b0d1cae5395e28da746ada1ab668d5b341b361b38835a6cd86b4d9b06b3668d66cd078f0d69b346b36681ce4d9c1b4da8cd9b1ce0d86cd8d9b0d9b1b4d8359a6b361b34d99a0f4e1cd363669b340e71ad4d6a1b37035b1ab61d3a1b35a369ad06b41ad3668d5ad0d66cc6ad9a0e66b358d6b039c66ce0e719b38e706c366c6d361acd8d9a6c1b34e668d9a6cd81d3a3a743669acd1b34d9b01cd36a6d4371b06ad98d5b343a74356a6ad46b4d683580ec5d9b146bb35a2d06e38b6cd8a39c7385ad69ad1680
  decide +kernel

theorem part_llrllllrlrrrlrlrl : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d2eb61e4d9d3830dd3a43678c5b3c9d0e9c74e8371c6ce6c39b0761b4da369b4381ad8ba733a741d92e99b636c180
  decide +kernel

theorem part_llrllllrlrrrlrlrrl : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb9c69b0ecc366c6cd86cd8d9b06ce366399b1ce381ce36c7835a71acd8e5b00eb1ad9a6c1ad4d99cc36d0d5b1ccd61ad365b00d6c6c6b398d9b06d9c346b71c3ad11ad35a68e4d99cd361d20d9c7386cd8d9c1cccdc71cc1b6370d9b1cd835a66b636366c06cd8d9b0d66b1b4d8366c6ccd86ce366c0db1b61ad8d6c1b36359b0d9b1b3601cb4d99cc36c366731b38d9a1acd99cc0d96cc6cb6687386ccd98d9a6cd8356cc6ad9806cb9c731b0e5b8d8d8366c6b361b4d8d9b06cd8d8d9c3666c6cd8e606d8dc36c6d8369b1ad1acd8d69ac035cad1b2d99a6b41b3366366c6ce0d69ad0d99cc6ce36706ccd8d99b3400
  decide +kernel

theorem part_llrllllrlrrrlrlrrrl : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1adc8de435e391add88369b51d3a1b358d9ac36b1b580f19e8f035c9cb91cb670e66ce0e5b31ccd9c0dc9e40dcc6e61b58eb07a398f46c36d8e1bc606d363a70d9b31b346d636b01ad8db0d6c6b5a0d9b1cd86cd8d9b01acd3966b0d669b2d358359a6b4d61acd3599ac0ea6b4d6c35a6b600f16e8e1b8ba761c1ae61cb4e9748e69b361b4d6c1cd359ac39a6cd6072ce5c81ce33ad875a1ce0e7174e8d8371e1ada3741b8e366c7380d99a6b31acd359a1b8cd3666369c672733341ad36369b0d66c6b1b358d681ce8d6c6d86b6366c00
  decide +kernel

theorem part_llrllllrlrrrlrlrrrr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ba2de46e839c673a39c0ec35a6b91b358db0e5b386cd7035b03a746c6d636c3b1d0738ce71ce078e36c6e0e6738d81ab6359ac359b1acd60d9b1b361b36366c0db4d8d69ad803666b35a371e1b358dc1d074e3e27435a6c74d86b34d635a6b41b3639c366c6cd81b9c6d8dc00
  decide +kernel

theorem part_llrllllrlrrrlrlrrr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_llrllllrlrrrlrlrrrl part_llrllllrlrrrlrlrrrr

theorem part_llrllllrlrrrlrlrr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrllllrlrrrlrlrrl part_llrllllrlrrrlrlrrr

theorem part_llrllllrlrrrlrlr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrllllrlrrrlrlrl part_llrllllrlrrrlrlrr

theorem part_llrllllrlrrrlrl : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrllllrlrrrlrll part_llrllllrlrrrlrlr

theorem part_llrllllrlrrrlrrl : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x78af14e578a3a7474e86ccd8d9a6cc366c6ccd81d38e9d06b935a0e5729e2bc51d3a3a750d69b361cce6706cd3663969b3603974e0e96d274b690395ca6ae51d3a8e9d0d9b1b361b36366c0e9d1ce835a6b41e2bd14e578a3a751d4ea1b3363669b30d9b1b33981d3a8e9d074ba4d7480
  decide +kernel

theorem part_llrllllrlrrrlrrrl : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3789b91e2d9b8637620e5c9cba439d3a1c6cc72ecd86d9c1bd80e5d3b0f407366c6ce1b36343a374d9b0d6c6ce070e72ce58791cd9b1cc6ce343a0733a70e74e8369b0d9b1b670e8db361cd9c0738e36c7474ec039c71b38ce58d719cb06b4cd6c731ad8c74d8ec606cd8e35a6b3439b1c6ce339636719cb006ae67713a1d3a3a9d403b37261ace9721e64de8ecd81c6f431cec6cd86b636703a375b0e9b3607035b363631b58ce9b361cd9c1e8eb80db467635b0dd0366c71b36398d9b1a3b1cc6b6306cd638e9b361d367076c3a6ce00374e99d3a00
  decide +kernel

theorem part_llrllllrlrrrlrrrr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x799b4e0d9cb0eca7a760ce4fb0e9b3071de8381ab69b1a36975c3a3878ba7461accdb1c9cc73983699b670da370079ae9c03d1d1b7a268d999b8ce9d1e0d9c0f40
  decide +kernel

theorem part_llrllllrlrrrlrrr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrllllrlrrrlrrrl part_llrllllrlrrrlrrrr

theorem part_llrllllrlrrrlrr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrllllrlrrrlrrl part_llrllllrlrrrlrrr

theorem part_llrllllrlrrrlr : start.l.l.r.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrllllrlrrrlrl part_llrllllrlrrrlrr

theorem part_llrllllrlrrrl : start.l.l.r.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llrllllrlrrrll part_llrllllrlrrrlr

theorem part_llrllllrlrrrrl : start.l.l.r.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1e8b793974e827a0da9c9c9e8d78e1ae6618db59ad04dba2721d3a8cd6b198d6a35b8c7919e70d69ab60e86b58e3a4d9b19c1d35b30e35b3471c072e74740
  decide +kernel

theorem part_llrllllrlrrrrr : start.l.l.r.l.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ea2f45e4e572e4d9831e90e9e4d6b4e0b5c9cb906e9e70472b4e5728e71d3a1b4d6396c359ac6b4d60746b935d20ea9cb9c365cb635a0ce9749d2e900ecd85d39c6ce1ad9c0e1bc961b2eb1e2e4db16e20ec9d1e49ad8d6c35b1b360e6731b3636703ae700ecf1867671acd686cb66c0f01cae5359c6cd8d61b6661d3a1ad3668e35b31d41d92ea7406b7a461d636cd85c8db66b0b9c435a9ad474da6d43351ace5728dc6e86b4d5ac1d873620d9c6b361ab6687a1b9c3b06cd8cd6c70d8793336cda18d6c59ac1acd98d9a6cc3669b31b34d9a0db36359cc0dce1b360d9b466cd8e706c366c6cd39c1b2d9a6c1bb21b38d69ad4366c1ad35a38d9b1b60d680f1c6eb628fa500
  decide +kernel

theorem part_llrllllrlrrrr : start.l.l.r.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_llrllllrlrrrrl part_llrllllrlrrrrr

theorem part_llrllllrlrrr : start.l.l.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llrllllrlrrrl part_llrllllrlrrrr

theorem part_llrllllrlrr : start.l.l.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r.r (by decide +kernel) part_llrllllrlrrl part_llrllllrlrrr

theorem part_llrllllrlr : start.l.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l.r (by decide +kernel) part_llrllllrlrl part_llrllllrlrr

theorem part_llrllllrl : start.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llrllllrll part_llrllllrlr

theorem part_llrllllrrlll : start.l.l.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x752b5ac53a3a4d66d33456ccd66c3a89d6b1474ad6c53a0
  decide +kernel

theorem part_llrllllrrllrlllll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e9e31c2f524d6e38e77070e95b6933ca41d1e969bd48e3ad29188e8
  decide +kernel

theorem part_llrllllrrllrllllrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x72d356e919c8
  decide +kernel

theorem part_llrllllrrllrllllrrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ba5ac8e3698e5a9ae38e66d06e5b21cb396d238359b3343ac5c9bb4d0e3b2c47943a5b3a399b839d072da4ecd8741e74637886cd8b99e386b58d73035ac5ce3a1f1c399ce03a5ad8d9cc3c1ba4eb58701cb33999cb06cd6b0eb839c6cd3666c1dc9b60356738d6b0f035b16a6cd366c35ac3b1c6ae581b5ac5b20dccd36730e706b5b1b31b8d9b076381da70d6cd3668e9c06d38d6b0eb5836b1b61b34d99b06b6669ce3980d659b4db0da8f500dd2d6b119c9b4ba4d66cd17334d99cc3a0f4ba4374ba9180d72d15f48b4dc9d9d1d05f488ea3cb169b748bd2c475035a6b4cd1d1e5274cd3e8c7c474c3a36b58b56cd11c726b52d713669b3361d1b393730d6b036b58b5a436b52d6a461d41d6b17520
  decide +kernel

theorem part_llrllllrrllrllllrrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4da668ea3ca4e99d31e9ad18de88e986b51d2cd66cd1783ca3d2e918dc59b63b0d6b0ead681b5c586d66cc5b3a23835cb03ab962f290ea56b998b572c470
  decide +kernel

theorem part_llrllllrrllrllllrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrllllrrllrllllrrl part_llrllllrrllrllllrrr

theorem part_llrllllrrllrllllr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrllllrrllrllllrl part_llrllllrrllrllllrr

theorem part_llrllllrrllrllll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.l (by decide +kernel) part_llrllllrrllrlllll part_llrllllrrllrllllr

theorem part_llrllllrrllrlllr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d5aa3aba9748ea316ab54334
  decide +kernel

theorem part_llrllllrrllrlll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l (by decide +kernel) part_llrllllrrllrllll part_llrllllrrllrlllr

theorem part_llrllllrrllrllrlllll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e56ea5d48e345d238
  decide +kernel

theorem part_llrllllrrllrllrllllrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e56d5ad17233914
  decide +kernel

theorem part_llrllllrrllrllrllllrrll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cd7c922
  decide +kernel

theorem part_llrllllrrllrllrllllrrlrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d4
  decide +kernel

theorem part_llrllllrrllrllrllllrrlrrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d96c8e398db2d647c8796c8c38d7272f261366b173398e71e30e1acd68b669ccd1b34d9c86b606d2d6c4eb36359ac21d2d5cb44ecd399a6c239d6cc41b4d8b5b1ce1ce1b0da65b34d9c8d6c366c0d9b17339c2759ac6b358435b17334e9cc386b62e6727331b8cd9c86b606cb693b34d66c206ad9a1b2ec71ab6836d2356b45b38e6369ace0c6d6b443a71ad4e86ce61ce4f0cd9b361d9b06ad68dc0d96ce4dcc20d5ad0356b45c9bab5a23398d96c9d69ad119bad88c2d726b6e2610d5ccc5e526f48e34e5ad627666b3611bad621bd230b6b94b91c69ad62e4da71c9b368da705a8dae58b43752e91846d72c5e520
  decide +kernel

theorem part_llrllllrrllrllrllllrrlrrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab99a2da93c9d6b11c731d2d5ccd13a5acd3669ac23c9d5b34437a91c1d1b7138e4d974ec3a1b6472d5cb138236ae668ba90dad4bca470
  decide +kernel

theorem part_llrllllrrllrllrllllrrlrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrllllrrllrllrllllrrlrrl part_llrllllrrllrllrllllrrlrrr

theorem part_llrllllrrllrllrllllrrlr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrllllrrllrllrllllrrlrl part_llrllllrrllrllrllllrrlrr

theorem part_llrllllrrllrllrllllrrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llrllllrrllrllrllllrrll part_llrllllrrllrllrllllrrlr

theorem part_llrllllrrllrllrllllrrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d2bad62e471c8b4
  decide +kernel

theorem part_llrllllrrllrllrllllrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrllllrrllrllrllllrrl part_llrllllrrllrllrllllrrr

theorem part_llrllllrrllrllrllllr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrllllrrllrllrllllrl part_llrllllrrllrllrllllrr

theorem part_llrllllrrllrllrllll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.l (by decide +kernel) part_llrllllrrllrllrlllll part_llrllllrrllrllrllllr

theorem part_llrllllrrllrllrlllr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b966d5ccd16b948e3917238e4
  decide +kernel

theorem part_llrllllrrllrllrlll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrllllrrllrllrllll part_llrllllrrllrllrlllr

theorem part_llrllllrrllrllrllrlll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x72b791c7948b5ae53874e371c726cd8d9c1d381ae9c6b94e06b58b65ad1b2e661ad6983ab56237a1c1d9a6e6135b6371c36738dc0e60f49ad99a6ce61cc0dc9dc1e519b366d0d9b360db1c69b3636c36c60ecf206b2b6726cd9c1ae51e01ea744b3a95d334d6c7474c395b8e390c7a947a523ca0
  decide +kernel

theorem part_llrllllrrllrllrllrllrll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d334d6c7474c3966e38e43366e1ad1ad3a1b68d8d9bb035b1ad0738dc35b1d0e71ce1b38d701aba668d5e94cd03a9d174cd35b1d1d30e666e38e90c3a56ad699a3a56b4e8d0c7a50e71b61b4e8738d9cd07363670e6ce606ae99a3574cc1ce36b61b8366c6cd839c73639b039c738738e707339d1ce03c5d89d1b1d337839c5d88e5a741cad658f4a3a63566ad69ae072b5961b2da4f388074cd36c7474c395ce390cd9bb06b61ad3a1b5b0dd8366db0366c6b41ce370d9c399ce1ce8d81abe899a357a533406ae7468e95ce34335b1ad1d31b3635b0d69d06b635a3a639c6b61ad8e81ad4d74a0e95d2b5a7468e95ad3a343036bca1e475733127a8f334d9c74c0dea0e5b8e98dad3a0ea475ac40
  decide +kernel

theorem part_llrllllrrllrllrllrllrlr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1dc6e386e7068e5b3639c7383763b03b1835ce393673839874e39c7386e361b3639c6e076380dc9c73398d36c6c6b906b66368e66c6cd86b336706cd8d9b0d9b1b3601ad4db235ac8d96ce361ad6c61cce635a3671b386ce601de43b67136cd80dd9b9803ca7b1479ce1e13b39c738373839072da6d3c1b360f30ec5ad366c6cd8366cd81ecd876037387874e34da7476307706cd9b0ec366c6cd86cd8db06b4d9a366c6cd80ed9c3cd800
  decide +kernel

theorem part_llrllllrrllrllrllrllrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrllllrrllrllrllrllrll part_llrllllrrllrllrllrllrlr

theorem part_llrllllrrllrllrllrllrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x74ed3c237a436ce3a1e47239d474ed3886cd7339c1d0dccea303d4a572b999ce1ab7063d4a3a91e50
  decide +kernel

theorem part_llrllllrrllrllrllrllr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.r (by decide +kernel) part_llrllllrrllrllrllrllrl part_llrllllrrllrllrllrllrr

theorem part_llrllllrrllrllrllrll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrllllrrllrllrllrlll part_llrllllrrllrllrllrllr

theorem part_llrllllrrllrllrllrlrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b8e3d1e0f25799c38f5290f96c1aecd6366c078d796ce01e63d8e0f31ec701ad3730ea366e386cf1e61bc0733372c71ad0396b4d723a0ea576334d9b1d878c3a3691ea50db86c6b399a1b66c35b0d974e31dc475b133986ccd635ca36966cd39b0b1b5b1406d38db31b361acd9a074cd369c7630e8d35d89ad1b3638762e935d88d9e8c6b606add2e46686ccdca0ea572d369c722d00
  decide +kernel

theorem part_llrllllrrllrllrllrlrrllll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b369ae9836c366ce3c1b65b21d68e1b3a760d9b38f0366e1b5a03bc38e935d31ad3a0359aec635d306cd686cd68d72cdb1c836746b666c6ce3580d99b1c738e873362dc71ab59a0365b3386ad99ad41d2dc9396ccd9b083ac79c781d63ad8e81ccd6c35d33a740d9ad86b66c6b1b38d9b006e35cb439ad99ac0d65b33a1b2db1c6ad9a006af387a781e3ae81ab3ab6618e56ac1d3b83c9e9c0eb19da709b3ab98600d749ad1b63b06cda35d26d81cb3b2d471c86b72c1d8ba4ec5e623b1d1d8e86cf1d03674b47633a63b19d8c0da96b26b52da78741bd21bd48c6cd36c38e6743666e1d1ce356ccd03696c9ab662e71d03a5b49d2d9a6cd846f5203666e38f293c7706c6ad8e00
  decide +kernel

theorem part_llrllllrrllrllrllrlrrlllr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b9d99a1ceb4d81b5b360d96ce360de706ec0763b6436763a1b3ac7600e5d9c68f4e3435ccd9c3c70766c6b61d8e039738dc1ae71b06ce399b8e0d9c74e371d01da783b4ec0ed370766c9b5b003b671a1dccd07663a3ad31e435b4e366c1f1c1d66b1ad83b68e800ec66d63b23b499cc3766c1c6e658f2c0766c34e66b35a39c1cb59ad1d8ec0738e70e71da7406b4da368d9b1ae9835ac5b363a0ed1d673981bd01d9a6d87383ad368f1c0d6cd87d380db1c6b366876741b638d9a6cd83b670db01b8dc38f0e6c6d86b61d66d000
  decide +kernel

theorem part_llrllllrrllrllrllrlrrlll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrllllrrllrllrllrlrrllll part_llrllllrrllrllrllrlrrlllr

theorem part_llrllllrrllrllrllrlrrllrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6bb135a39b1d8369aec46ba639b03966da5b238e4396ae6683b19d8c75b0cec61b63b0f1e703659bb806b4f31748ec7473a1d8ec3b1d8074b5b13b34db0e8375a90dea46359b16ce3a1ad8b6c786ad9a06d2d6c4e96d36c3a072da93b3366c237a901ad34de871b9631e3b3a0de0e59ab1d403b19a6b4e8ec61d1b278cf46366c3966b1e0ee19e70c6cf186acdd83966ac0e59bad238d0d66c6ae6680
  decide +kernel

theorem part_llrllllrrllrllrllrlrrllrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6dc6e0ee0d967336a3c1b7161b5b13c8d9c1b3ace68760d6ce3c0d65b38da1d6c46ec380dce3a7079c1b8e359b343b4ec0e66ad9876b1d80dc6c6d1e8738e8ed3680d71b86e46cd8f21ad62d9b11da8ecd366a0dda80f336366c1ec707669ad60f6381ccd9cc3b3c0d6ad9a1ec7601b363a66d8e83671d33b1c0d71b46e46cd8d720ecd368766c9ce41dc8eccd9a800d9b8e1b66e07334db2c71cb41b3a9c793836763a3b1e6035b459b362f41ba5872d6933661ce3a3c399d1d9d035c59ce2e0d6b16cd89d6c46f50e00
  decide +kernel

theorem part_llrllllrrllrllrllrlrrllr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llrllllrrllrllrllrlrrllrl part_llrllllrrllrllrllrlrrllrr

theorem part_llrllllrrllrllrllrlrrll : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.l (by decide +kernel) part_llrllllrrllrllrllrlrrlll part_llrllllrrllrllrllrlrrllr

theorem part_llrllllrrllrllrllrlrrlr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7b23d9b183e71b06bb3635a03a790
  decide +kernel

theorem part_llrllllrrllrllrllrlrrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrllllrrllrllrllrlrrll part_llrllllrrllrllrllrlrrlr

theorem part_llrllllrrllrllrllrlrrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x73d0e7ac0e399c770e399a7335a072da761d074ae99a6ce8e61d18f52875c3ce36730d9b380d5cb59ad0366719b35b0f0d673343ad072b99a6ce61d180
  decide +kernel

theorem part_llrllllrrllrllrllrlrr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrllllrrllrllrllrlrrl part_llrllllrrllrllrllrlrrr

theorem part_llrllllrrllrllrllrlr : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrllllrrllrllrllrlrl part_llrllllrrllrllrllrlrr

theorem part_llrllllrrllrllrllrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrllllrrllrllrllrll part_llrllllrrllrllrllrlr

theorem part_llrllllrrllrllrllrrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7652cdad6a61d475a4a33b1e16ae668d87368db0b5b1ad1d31ce370d6c741b98db3806e8b366ce1b6174ae668d6d01acb958b671b1b3986cd8cd99b381b2d7260eb4ce666b4236cdca1c1d38dc71c9b370e707383a71ce39c366c6b60e71ce1ce36703ad87603a71ab998e1b64f2371c74c738dc35a741e4ec0365ac6b9986b5a46b63366c6d0d96cd8d836731ad1b38d9c367301ab562d9c66cd1b4b671b06ad6981e3ce34d9ca0dea01d6a7a513a34ea75174cd35a7474c399a6e38e9831d6a7511e9d130e5764b036b666d163a3d253719b64ec8d5ccd1b077461d65ccb44ce43a90
  decide +kernel

theorem part_llrllllrrllrllrllrrrl : start.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6f12d7631d1bcb36720e1eb90d771c738dc039aeb901b573344ce4d6b16cce63671b383a91dac46d5cb16380
  decide +kernel
