module

public import PeakReview.Proofs.BoxExtended.Part009

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7961 leaves, numbered 76730 through 84690 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrrlllrrrllrlrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x73363c6730e66c74cd835a6b46ae5a1b58e3663671b0da71b1b38e06db06cd8d966b0db06ad4d58e667272c36d8359ac6e06ad4db235c71c9cb0dad35356a0d9ac6d683669b346d9a1ab6039ad35a397272e40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b6c33b18db619b630ec9c76386dd138ecc7035c9ae4763b066c72d3968e5c9cb90e671b5a6a6ad4387338db3470766c9c3b34e036ce9d01ae4d723b1d833635a6b472e4e5a1b38da70d9c6ce0ece1e06d9d3a01d9cc6ce61d8ec1d68eb4273a7443b36366c3b18f1e139d3a2036c72e4e5c8f27980
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.l pass_llllllrlrrrrlllrrrllrlrrlll pass_llllllrlrrrrlllrrrllrlrrllr

theorem pass_llllllrlrrrrlllrrrllrlrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6cce66c365b30d9b1b56b46ad438f3870dab535a6b41c6d9b0c36d4d871d8e1b56b46ad438ecc701b66c1b3a66c763398738e3a71b036c1ab536a36ad4d69a871b668c6d9ab0e36c61b56a6ac38dac70e6cd1c6ce036b60e674cd8d99c39c71b21b60733c9c74e1b64e3b1c1b370d9ce036b4d68d69ad036cce71c39721b66ad40d9b1b64e39c35a71ae0d9b86b4e06d69ad1ad35a06cd97272c36cd58039ad35a397272e40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d8ce98db619d8c39c731d38e7035c9ae4763b066c72d3968d5cb4399c6d69ad1ad35a0e1cce36b4d68d69ad07075d3a270ece9d1380dab53a7406b935c8ec760cd8e5a72d1cb4e5c87338dad35a35a6b41c399c6d69ad1ad35a0e0ece9d1387674c9c06d5a9d3a01d96c9b1d68eb4273a7443b36366c3760eb475a139d3a20371cb939723c9e40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.r pass_llllllrlrrrrlllrrrllrlrrlrl pass_llllllrlrrrrlllrrrllrlrrlrr

theorem pass_llllllrlrrrrlllrrrllrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l pass_llllllrlrrrrlllrrrllrlrrll pass_llllllrlrrrrlllrrrllrlrrlr

theorem pass_llllllrlrrrrlllrrrllrlrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cb4e5a399cc7339839ad35a3c9e41c735a6b472d396838735a6b4793c838dab535a6b41c1ab535a6b43b1d8758eb036d8366b4d687339399c8da66e31b4cdc606e0d59ad35a1d8ec3ac7581b6c1ad69ad0e67272d1b4cd98d99b303700dab535a6b40d69ad1cb939721b66b4d438db4636cd5871b8c36ac72e4e5a3719cc7336071d8d9b2c386d8d59b2d90e39b4701b6ad40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ab5a3969cb436b4d68d69ad071b66b4d68386d5a9ad35a0e36cd5a8706d8e67272e46e8cf18dc66e303c3672d3968e66c733981c36ad472e4e5c8dc678c6e33981e1b8e5a6a7334e668380db35a6b40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x72e4e5c8e6731cce60db1ae4d723cc7981c735a6b472e4e5c83874d69ad1e4f20e39ad35a397272e41c1ad35a35a6b43ac758758eb036d8366b4d6878ce63c6730db271b6c31b64e36d8606e0d69a9ad35a1d63ac3ac7581b6c1b35a6b4399cc733986d38db618da71b6c303700dab535a6b40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r pass_llllllrlrrrrlllrrrllrlrrrrl pass_llllllrlrrrrlllrrrllrlrrrrr

theorem pass_llllllrlrrrrlllrrrllrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.r pass_llllllrlrrrrlllrrrllrlrrrl pass_llllllrlrrrrlllrrrllrlrrrr

theorem pass_llllllrlrrrrlllrrrllrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r pass_llllllrlrrrrlllrrrllrlrrl pass_llllllrlrrrrlllrrrllrlrrr

theorem pass_llllllrlrrrrlllrrrllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r pass_llllllrlrrrrlllrrrllrlrl pass_llllllrlrrrrlllrrrllrlrr

theorem pass_llllllrlrrrrlllrrrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l pass_llllllrlrrrrlllrrrllrll pass_llllllrlrrrrlllrrrllrlr

theorem pass_llllllrlrrrrlllrrrllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7339399c8db619e31b6c33c60eb466c6ce1d68cd8d9c1ad35a397272e439726b358d66b036c35a6b4d68759c6b381b0d69ad1cb939721cb9359ac6b3581b61ad35a6b43ace359c0d80
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad35356a366c6c9b2e436c359ac6c3566c72cd86d86b4d836599a9b46b4da1aada3b035c71c9a6a6ad4d8d6991aad66b072cad599a8ec1d3a8f40da69b4d1e5c8cd8d6c3cb919b31b3606ccd98d99b30d66b1b3580d9b1c72762e4762e4d86ad4da69b48e5a6a6ccd8d90359b1b86b61ad8e1ab638e91ab58e8e931b4d369a3cb919b31ad87972336635b03666cc6ccd87363c072cd3535674ba46acd80
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6db0e3718db471b30dad351ab53969a86c6d368e1b56366ac3639c70359ab51b9721b86ce361ad3a370d9b06cb64d99c7239c7274e390e6acd69a8369b1cda0d9cb1b347366ac1ccd80dad351ad35a397272e40d99b1b26ce3635c706b638e4d6c71d21d8d59ad3503719b31b3361b4d8d8d9c366c6c1ce3635b0d6c70d99cd8761ad8e06d5a8d69ad1cb4e5a072ce58d668e6cd580
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r.l pass_llllllrlrrrrlllrrrllrrrll pass_llllllrlrrrrlllrrrllrrrlr

theorem pass_llllllrlrrrrlllrrrllrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e3969cb473398e67303636726ce46ccdc63666e306b59c35ace0e5ad1cb5a073a7474e80ec72d3968e6731ccd81b1b3935c8d99b8c6ccdc60d6b38759c1ad68eb40e74e8e9d00e6e3c371e07633c636c6730f31b1cc763639c06ad4d69ad0d9c6ce1bacd60e3663759ac1c6ce01b3b26359b64e0ec760e66c6c9b38d90e6d47671b3806d4d6e1e1adc3c0db19b31b3361b363636c70356b1ad35a1b38d9c3759ac1c6ce1bacd60e36700d66d9386b36c9c1d8eb06cb361b356b43b38d9c00
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r pass_llllllrlrrrrlllrrrllrrrl pass_llllllrlrrrrlllrrrllrrrr

theorem pass_llllllrlrrrrlllrrrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r pass_llllllrlrrrrlllrrrllrrl pass_llllllrlrrrrlllrrrllrrr

theorem pass_llllllrlrrrrlllrrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r pass_llllllrlrrrrlllrrrllrl pass_llllllrlrrrrlllrrrllrr

theorem pass_llllllrlrrrrlllrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l pass_llllllrlrrrrlllrrrlll pass_llllllrlrrrrlllrrrllr

theorem pass_llllllrlrrrrlllrrrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7359a72d35a0e36cd668636cd69a871b68c35ab51cce4e5c8db619b8c6e33981e1b63969a9ccd394386d8e5c9ca6e3398e66838e6b4703966b38d9c1e58736ac1b58cdc1b968e370e66c1d338d9c3671ac359b1d3a1af1e06e1b3563b0d86b363b0d8d9c6c0ec7474e1ad35ce0d69ad80d6b4d46b4d68d726b40d666c9b38e36472cd6c5a1d366ad40d66c6b26ce36358d9b11d2d35a71c86d58d59ad3506b4da39b00dab51ad35365c9cb40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b63c9e4763b03c3672d35a399c9cb9070db1e4e8ec741c7359a9cb4e5a0e0e9d16d586c6acd69ad0d99b8c6cce61b36c9c366d3036d81d32d8d8d9ad35a1cce6399c8d9b4c6cd981b80ec761a66cb1ace39c359b386b3583967a3c0da6ace9d01d8f0b358e5a6b36359c1b61cdb01ab35635cb0dc3ae63361ec66c1d68eb41d8ec274ce9d0e9d10d9c6c799c3b383ad1d683c784d9d3a1d3a20356a72d39686cce4e5a366cc6cd980
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l pass_llllllrlrrrrlllrrrlrll pass_llllllrlrrrrlllrrrlrlr

theorem pass_llllllrlrrrrlllrrrlrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b35a6a3969cb46cce4d9720
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrrlrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1acd66b0f2c3636b19c36cd1c6c74ce0d726b47663b21e3c3b1d81b6c1ad358e5c9cb90e59ace36703706b4d68f2790f19d8f0370d9a72d351ae71c86c0d6d31ad86b98ec1ad3cb19ad5a8dcc0d69ccdb1d803566b4d6872d35a359b26b390399c6b1b33586b4d5a8dcb436369c6c35a746c6ce0763a3a70d9d3a1ad86b98ec06d58d69a9cb4d680
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrrlrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b5a38e399c3b19c6ce0d69ad1cb939721cce4d66c6b381b86cd35a6a35ce390d86b363969cb4366ce39c0d8d66ac7961b035cc761ad8e86e9c72335ad351b359b03a66d8eb03a66d8dad06b9c0366b4d46b4d68d97272e40
  decide +kernel
